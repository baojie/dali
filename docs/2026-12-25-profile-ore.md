# Where the time goes: a perf profile on ORE 2015 classification

Roadmap item 4 (GPU assessment) starts with this question. Measured, not guessed.

## Setup

- Build: commit `3be774c` (v0.28.0), `daliowl`, compiled with Lean 4.36 (the repo pins 4.37.1; it builds as is).
- Tasks: 14 ontologies from the ORE 2015 classification sample, produced by `scripts/ore.py`'s `task()`:
  8 from the EL track (from 865 to 13,861 classes; two of them time out in the v0.28.0 baseline)
  and 6 from the DL track (11 to 4,361 classes). They are the slowest passing ones plus two timeouts.
- `perf record -F 499`, flat profile, each run capped at 150 s (all stopped by themselves within 12 to 92 s,
  or at the cap). Shared 128-core server under load, so wall times are noisy; the percentages are what matter.
- Reproduce: build `daliowl`, dump a task with `ore.task`, run `perf record -- daliowl < task.json`.

## Result

Share of samples by category (top three per ontology; a category is a sum of functions):

| Ontology | Graph.* | Runtime (alloc, free, refcount, closures) | libc `memcmp` (string equality) | Other |
|---|---|---|---|---|
| EL 9612 (9,158 classes) | 18% | 11% | 28% | supStep/refine 16%, List/Array 9% |
| EL 1493 (6,584) | below 9% | 9% | 31% | List/Array 18%, Concept compare 15%, supStep/refine 10% |
| EL 4655 (4,358) | 45% | 29% | 9% | supStep/refine 7% |
| EL 3313 (865, 3,353 axioms) | 49% | 21% | 11% | |
| EL 13578 (1,191) | 39% | 28% | 6% | List/Array 14% |
| EL 8864 (8,463, timeout) | 26% | 45% | 5% | List/Array 12% |
| EL 2129 (5,879, timeout) | 34% | 42% | 3% | List/Array 11% |
| EL 15793 (13,861) | 19% | 23% | 9% | supStep/refine 19% |
| DL 15944 (3,679) | 46% | 21% | 13% | supStep/refine 8% |
| DL 8744 (1,836) | 44% | 21% | 24% | |
| DL 6817 (776) | 60% | 6% | 21% | |
| DL 6999 (85) | 74% | 22% | 0% | |
| DL 9772 (4,361) | 45% | 32% | 8% | supStep/refine 6% |
| DL 13762 (11) | 41% | 7% | 0% | List/Array 25%, Concept compare 16% |

What the leaves are:

- **Graph.\*** is `Graph.holds`, `extensionB`, `related`, `nomOf`, `Table.get`, `checkGCIs`, `checkDefs`: evaluating
  concepts on the nodes of a finite graph. This is the model checker (`Graph.check`, behind `check_sound`)
  and the code that reads checked models in `refine` to prune candidate subsumers. The biggest single
  functions are `Graph.related` (25% on DL 15944), `Graph.nomOf` (14 to 22% on DL 8744: an association-list
  lookup by name) and `Graph.holds`.
- **Runtime** is allocation and reference counting of small objects: boxed `Option`, closures
  (`lean_apply_*` from `extensionB`'s `adj` and `nb` arguments), lists built and reversed.
- **libc `memcmp`** is string equality on class and role names (`lean_string_eq_cold`), reached from
  `List.elem` in `supStep`, `Concept` decidable equality and `nomOf`. Names are compared as strings everywhere.
- Search proper (tableau expansion, backjumping) is hardly visible as such in the top functions.

## Reading

1. The time is not in an inference loop that is hard to speed up; it is in checking and refining against
   finite graphs, and in plain data-structure overhead: string keys, association lists, closures, boxed values.
2. That suggests CPU-side wins first, each with no effect on soundness because the checker keeps its shape:
   intern names to `Nat` ids (kills most of `memcmp` and `nomOf`), arrays or bitsets for `related` and
   concept extensions instead of lists and closures, a worklist in `supStep`/`refine`.
3. What remains data-parallel after that is the same work the checker does: concept extensions over many nodes
   (bitset operations) and refinement of candidate pairs by many models. This is where a GPU could help, but only
   on graphs with many thousands of nodes, and the GPU would be an untrusted oracle whose result the Lean checker
   still verifies, so the Lean-side check stays on the critical path.

## Limits of this measurement

- Flat profiles only. Call-graph sampling (dwarf) could not unwind through Lean frames, so there is no
  inclusive split between "search", "model check" and "refine"; the categories above are by leaf function.
- 14 ontologies, not the whole sample. Parsing and front-end time (Python) is not included.
- Not a CPU against GPU measurement; that needs the optimizations in item 3 first.

## First round of fixes, and a second profile

Two changes, both outside the trusted statements:

1. **Short, shared names in the front end** (`OwlBench.lean`): every distinct class or role name becomes
   `n0`, `n1`, … and every occurrence of it is the same object, so equal names are equal by pointer
   (`lean_string_eq` returns early) and different ones differ in a few bytes. The original names are
   restored when the answer is printed. The answers are identical on all 14 ontologies.
2. **`extensionB`, `.nom` case** (`Dali/Graph.lean`): `g.nomOf a` was evaluated once per node
   inside the table (a linear association-list lookup each time). It is now evaluated once. The proof
   `extensionB_eq` is unchanged. This one is an algorithmic bug, not a data-structure cost.

User CPU time, same 14 tasks, same build otherwise (a shared, loaded machine; read the large gaps only):

| Ontology | before | after | | Ontology | before | after |
|---|---|---|---|---|---|---|
| DL 8744 | 57 s | 3.3 s | | EL 3313 | 31 s | 12 s |
| DL 6817 | 125 s | 29 s | | EL 8864 | 45 s | 36 s |
| DL 15944 | 32 s | 25 s | | EL 9612 | 35 s | 31 s |
| DL 13762 | 125 s | 116 s | | EL 1493 | 34 s | 30 s |

The rest are within noise. The random tests (`dalitest`) print the same counts as before.

Second profile, leaf categories: `nomOf` is gone from the top; what remains is

- libc `memcmp` and `lean_string_eq_cold`: still 25 to 42% on EL 1493, EL 9612 and DL 15944. Pointer
  equality helps only when the names are equal; `List.elem` in `supStep` mostly compares different names
  of the same length (`n1234` against `n1235`), which still goes through the cold path. Renaming does not remove
  this; it needs real integer ids or bitsets for the candidate sets in `supStep` and `refine`.
- Allocation and reference counting: 20 to 50%.
- `Graph.related` on DL 13762 (46%): `roleB`-style scans of edge lists per pair of nodes.

Next candidates, in order: candidate sets in `supStep`/`refine` as bitsets over integer ids; `Graph.related`
and the `.ex`/`.all` cases of `extensionB` iterating the adjacency row instead of testing every neighbor
pair; fewer closures in `extensionB`.

## Step 2 (v0.31.0): `refine` reads the labels, not the names

`refine` ran `holds` for every name at every node of every checked model, and `holds` of an atom is
a `contains` on the node's label list: nodes x names x labels string comparisons per model.
Now `nameIndex` maps each name to its positions once, `refine` scans the labels of a node and marks
the names found, and the candidate rows are cleared in place instead of rebuilt by `zipWith`.
Same answers (a name holds at a node iff it is a label; TOP always, BOTTOM never).

User CPU time (same tasks, loaded machine):

| Ontology | before | after |
|---|---|---|
| EL 1493 | 16.6 s | 13.4 s |
| EL 9612 | 17.7 s | 14.5 s |
| EL 15793 | 13.2 s | 10.9 s |
| EL 4655 | 6.4 s | 4.6 s |
| DL 15944 | 13.8 s | 11.6 s |

The profile after this step still had `List.elem` at 10 to 16%. Flat profiles do not say who calls
it, and `perf --call-graph dwarf` could not unwind Lean frames. Building the library with
`-fno-omit-frame-pointer` (`moreLeancArgs` in a scratch copy of the lakefile) and `perf record
--call-graph fp` works: the callers of `List.elem` are `Graph.mayHold` (via `Graph.relevant`) and
`CModel.witness`; inclusive time: `Graph.check` 50 to 55% of the run, of which `relevant` all.

## Step 3 (v0.32.0): the labels of a graph collected once for `relevant`

`mayHold g (.atom a)` scanned the labels of every node, once per inclusion and definition at every
`Graph.check`: axioms x nodes x labels. `relevant` now collects the labels in a hash set once
(`labelSet`, `mayHoldS`; `mayHoldS_eq` proves it equal to `mayHold`) and `fixDefs` shares it.

One constraint found on the way: `Ancestry.lean` and others run the reasoner in the kernel
(`decide`), and the kernel cannot reduce hash sets.

## Step 3b (v0.32.1): a correction, and `@[csimp]`

v0.32.0 as committed used the hash set only for graphs of 8 or more nodes (`check` already takes its
plain path below that, and the kernel needs the plain definition there). Classification checks mostly
small models, so v0.32.0 gave only part of the gain: EL 1493 took 13.2 s, not the 7.1 s in the table
above, which had been measured on a build that used the set for every size. This was a measurement
error of mine (the baseline binary was built before the kernel fix), found when a later experiment
looked slower than it was.

The fix is `@[csimp]`: `relevantRef_eq_relevantSet` states that `relevantRef` equals the hash set version
`relevantSet`, proved from `mayHoldS_eq`. The kernel keeps evaluating `relevantRef`, and the compiled code
uses `relevantSet` for every graph size. `#print axioms` of `check_sound`, `relevantRef_eq_relevantSet` and
`referenceCheck_relevant`: `propext`, `Classical.choice`, `Quot.sound`.

Measured against the committed v0.32.0 (user CPU time):

| Ontology | v0.32.0 | v0.32.1 |
|---|---|---|
| EL 1493 | 13.2 s | 7.1 s |
| EL 9612 | 14.3 s | 9.7 s |
| EL 8864 | 21.2 s | 17.9 s |
| EL 4655 | 3.9 s | 3.0 s |
| DL 9772 | 4.1 s | 3.0 s |
| DL 15944 | 7.4 s | 6.1 s |

Rule for the rest of this document: compare against a binary built from the committed parent.
| Ontology | before | after |
|---|---|---|
| EL 1493 | 13.5 s | 7.1 s |
| EL 9612 | 14.8 s | 9.9 s |
| EL 8864 | 23.7 s | 17.6 s |
| EL 2129 | 9.8 s | 7.4 s |
| EL 4655 | 4.8 s | 3.0 s |
| DL 15944 | 11.6 s | 6.2 s |
| DL 9772 | 4.8 s | 3.0 s |

Answers identical on all 14 ontologies; `dalitest` prints the same counts as before.

## Step 4 (v0.33.0): the satisfiability phase asks a set, not every model

`classifyCore` asks, for each name, whether a model found so far has a node where it holds
(`models.findSome? (·.witness c)`, used only as `isSome`): names x models x nodes x labels. It now keeps the set of
atoms that label some node of the models (and whether any node exists) and tests membership. A name found
there has its witness node in `models`, so the certificate is the same as before.

This step was first judged a slowdown and dropped. That was the wrong baseline of step 3b: against the
committed parent (v0.32.1) it is a gain, on each of two runs.

| Ontology | v0.32.1 | v0.33.0 |
|---|---|---|
| EL 1493 | 7.0 s | 5.5 s |
| EL 9612 | 9.9 s | 7.6 s |
| EL 15793 | 9.3 s | 7.9 s |
| EL 4655 | 3.0 s | 2.0 s |
| DL 15944 | 6.2 s | 4.7 s |
| DL 9772 | 3.0 s | 2.0 s |

Answers identical on all 14 ontologies; `dalitest` prints the same counts.

## Step 5 (v0.34.0): ∃ and ∀ walk the adjacency row once

With the frame-pointer profile of the slowest DL task (ore_ont_13762, 11 classes, 524 axioms),
`Graph.related` was 49% of the time: `extensionB` evaluated ∃r.C at node i by taking every neighbor j of
i and calling `related i r j`, which scans the row of i again, so a node of degree d cost d x d.
`exRow` and `allRow` visit each entry of the row once and test the role in its list of superroles;
`exRow_eq` and `allRow_eq` prove them equal to the former scan over the domain, and `extensionB_eq` is
proved as before. `extensionB` now takes the adjacency table instead of `adj` and `nbrs` (`nbrs` and its
lemmas are gone). `#print axioms` of `extensionB_eq`, `exRow_eq`, `allRow_eq`: `propext`, `Classical.choice`,
`Quot.sound`.

| Ontology | v0.33.0 | v0.34.0 |
|---|---|---|
| DL 13762 | 86.7 s | 49.1 s |
| DL 6999 | 7.6 s | 6.3 s |

The others are unchanged (their time is not in ∃/∀). Answers identical on all 14 ontologies; `dalitest` prints the
same counts. DL 13762 still takes 49 s: what remains is `clash` and `Concept` equality in the search.

## Summary after step 5 (v0.34.0), and what is left

User CPU time on the 14 profiled tasks, v0.29.0 against v0.34.0, identical answers on all of them:
372 s in total against 144 s (2.6 times). Largest: DL 8744 33.5 s to 1.4 s, DL 15944 18.4 s to 4.5 s,
DL 6817 86 s to 19 s, EL 1493 19.2 s to 5.3 s, EL 3313 20 s to 6.6 s, EL 9612 19.1 s to 7.4 s.

The profile after step 5 (frame-pointer build, inclusive time) no longer has one dominant cost:

| Task | Where the time is | Next candidate |
|---|---|---|
| DL 13762 (49 s) | search: `findAwake` 66%, `List.elem` on `Concept` in `clash` 40% (with `Concept` equality 21%) | clash test over a list of concepts: an index by concept, or hash-consed concepts |
| EL 9612 | `relevantSet` 29% (every axiom, at each check), `refine` 19% | index the axioms by the atom on the left side (an API change: the checker would take a prepared knowledge base) |
| EL 8864 | `mayHoldS` in `fixDefs` 28%, `KB.define` 18% | the same index for definitions |
| DL 6817 | `Graph.related` 41% in the role-inclusion, transitivity and inverse checks (all pairs of nodes), `lean_copy_expand_array` 27% in `FState.refresh` and `CG.nomTwice` (an array copied because it is shared) | iterate the rows instead of all pairs; make the array unique |

A GPU would not help any of these yet: what is left is search and bookkeeping on lists and small graphs.

## Step 6 (v0.36.0): role inclusions and transitivity walk the adjacency rows

`Graph.related` was 41% of DL 6817, mostly in the checks of role inclusion and transitivity, which tried
every pair of nodes. The new `allNear` tests only the nodes in the row of `i` (`nbrIds`), since a test of the form
"not related, or ..." can fail only at nodes related to `i`. `all_range_nbrs` proves that, and `indexedCheck_eq`
proves the checker equal to the reference as before. The inverse check is unchanged: it fails at a pair when
either direction is related, and the second direction is not in the row of `i`.

First attempt: always walk the row. DL 6817 improved (19.3 s to 15.4 s) but DL 13762, a graph with few nodes and
many edges, went from 49.7 s to 62.8 s (two runs each), because a row there is longer than the graph. The
decision between the two paths is now made per node: rows shorter than the graph use the row path. The test
compares the lengths of the two lists and does not build `nbrIds`; the first version of the test built it and was
still 10% slower on DL 13762 (55.4 s).

Measured against a binary built from the committed parent (v0.35.1), user CPU, one run at a time:

| Ontology | v0.35.1 | v0.36.0 |
|---|---|---|
| DL 6817 | 23.5 s | 15.9 s |
| DL 13762 | 51.9 s | 52.1 s |

All 14 ontologies give identical answers; with six runs in parallel the times of the others are within noise.
`dalitest` prints the same counts. The array copied in `FState.refresh` (27% of DL 6817) is not done yet.

## Step 7 (v0.37.0): the table of `nomTwice` is no longer copied at every fact

The profile of DL 6817 showed `lean_copy_expand_array` at 27%, under `FState.refresh` and `CG.nomTwice`. In
`nomTwice` the fold over the nominal facts inserted into the table with `modify` and then read the same table
(`q.1[k]!`) in the same expression. The table was still referenced for the read, so every `modify` copied all of
it: quadratic in the number of nominal facts. The fold now reads the bucket first (inserting a fact never changes
whether an earlier one clashes with it, since the new entry has the same node) and then inserts into a table
that nothing else holds. The rest of `refresh` (the `++` on the view arrays) was not changed.

Measured against v0.36.0 (DL 6817) and the committed parent v0.35.1 (the rest), user CPU:

| Ontology | before | v0.37.0 |
|---|---|---|
| DL 6817 | 15.9 s (v0.36.0) | 6.6 s |
| EL 3313 | 6.7 s | 3.6 s |

The other ontologies are unchanged. Answers identical on all 14; `dalitest` prints the same counts. This is search
code, outside the proved checker, so no theorem changes.

## Step 8: DL 13762 again, two experiments without a gain (not kept)

After v0.37.0 the flat profile of DL 13762 (49 s) shows `List.elem` on `Concept` (about 20% self, named `clash`
or `clashBody` after whichever function the compiler specialized it in first), `instDecidableEqConcept_decEq`
(23%) and `Graph.related` (19%). A call graph from a frame-pointer build puts `findAwake` at 66% and the
`List.findSome?` under its second scan (the non-branching rules) at 50%. So the `elem` is not the
`clash` of `Tableau.lean`, whose name it carries; it is the `L.contains e` of the rules, run over the
label of a node, and mostly a miss (the whole label is walked).

Two experiments, both against v0.37.0, both with the same answers and no change in time:

| Experiment | DL 13762 |
|---|---|
| `Tableau.clash` with the negated names in a hash set (proved equal, `@[csimp]`) | 49.6 s → 49.9 s |
| `L.contains` in the rules compared by pointer first, then by structure | 49.9 s → 49.7 s |

Neither is in the repository. What would help is a set of the concepts of each node next to its label list, so
that a miss costs one lookup. That set belongs in `View`, which `decide` proofs evaluate in the kernel, and the
kernel does not reduce hash sets; it needs the same split as `relevantSet` (a plain version for the kernel and a
set version through `@[csimp]`), for a structure that has many constructors in the proofs. The other
candidate, an index of the axioms by the atom on their left, changes `check`, which many structures carry as a
proof. Both are design changes rather than steps.

## Step 9 (v0.39.0): duplicates removed in one pass

The flat profile of EL 13578 had `List.eraseDupsBy.loop` at 20%, with `lean_apply_1` (16%) and a boxed
`Nat.decEq` (9%): `eraseDups` called through a closure on lists of `Nat`, quadratic in the length. The calls on
the hot path are `nbrs` (the neighbors of a node by a role), the inequalities of a node, and the dependency lists
of the learning search. They now go through `dedupNat`, which is `eraseDups` for lists under 16 entries and one
pass with a hash set above. `dedupNatLoop_eq` proves the loop equal to `List.eraseDupsBy.loop`, `dedupNatRef_eq_dedupNatSet`
lifts it, and `@[csimp]` selects the set version in compiled code only.

Replacing the dependency lists alone changed nothing (8.97 s against 9.06 s); the gain came from `nbrs` and the
inequalities. Against a binary built from the committed parent (v0.38.0), user CPU, six runs in parallel:

| Ontology | v0.38.0 | v0.39.0 |
|---|---|---|
| EL 13578 | 9.0 s | 5.7 s |
| DL 13762 | 16.3 s | 14.4 s |

The other ontologies are within noise. Answers identical on all 14; `dalitest` prints the same counts. The 49 s
of DL 13762 that step 8 describes is now 16 s with v0.38.0: pre-model reuse and `nomLink` removed most of the
search there.

## Step 10: three more candidates looked at, nothing kept

Against v0.39.0 on the EL ontologies that are now the slowest:

- `refine` (18% of EL 9612) clears, for each node and each name true there, the whole row of `n` names. Doing it
  once for each distinct set of true names (a hash set of sorted signatures, same result because clearing is
  idempotent) changed nothing: EL 9612 7.67 s against 7.76 s, EL 15793 8.16 s against 8.35 s. The nodes of a model
  rarely share their set of names. A sparse row would help, but `cand` is read in many places.
- `relevantSet` and `mayHoldS` (12 to 20% of EL 8864, EL 2129, EL 9612) test every axiom against the label set at each
  check. An index by atom would reduce that to the axioms the graph can touch, but the result must keep the order of the
  axioms to be provably equal to `relevantSet`, so it needs a mask or a sorted merge and a proof for it. The
  saving is at most the 12 to 20%, and it needs `check` to take a prepared knowledge base (a structure that carries the
  index and a proof that it matches), which changes the callers that hold `Graph.check K g = true`.
- The scan of node labels in the rules of the search (DL 13762, step 8) needs a set per node in `View`.

All three are design changes with a bounded gain; the profile no longer has a cost above 20% that a local change can remove.

## Step 11: candidate rows of `refine` as byte arrays (not kept)

The literature survey (`docs/2026-12-25-gpu-literature.md`) ranked compact bit or byte tables second.
`cand` in `classifyCore` was `Array (Option (Array Bool))`: one boxed word per entry, so a row of 13,861
names takes 111 KB. The experiment made every row a `ByteArray` (one byte per entry, 8 times less memory)
and left the loop in `refine` as it was.

Measured on the 14 profiling tasks, user CPU seconds, against a binary built from the parent commit,
outputs identical on all 14 tasks:

| task | before | after |
|---|---|---|
| EL 9612 | 8.56 | 8.32 |
| EL 15793 | 8.80 | 8.92 |
| EL 8864 | 18.60 | 18.86 |
| EL 2129 | 7.62 | 7.36 |
| DL 13762 | 14.48 | 15.33 |
| all 14 | 105.3 | 104.1 |

The differences are noise. The row loop is not bound by memory traffic: it runs `n` iterations per hot name
and per node, and the cost is the iteration count, not the width of the entries. A bit-row would need
64-bit word access, which `ByteArray` does not offer in Lean 4.37, and `Array UInt64` is boxed again. The
remaining way to cut `refine` is to make the rows sparse (visit only the entries still true), which touches
every reader of `cand`. Not kept; the code is unchanged.

## Step 12 (v0.43.0): sparse candidate rows in `refine`

Step 11 showed that the width of the entries does not matter; the iteration count does. `refine` walked
all `n` entries of a row for every node of every model and every name true there, although after the first
model a row keeps only a few entries. The rows of `cand` are now `CRow`: `untested`, `full` (all names, not
yet refined, no storage), or `part bits lst` with the remaining names as a list (to iterate) and a byte table
(to test membership). Refining a `full` row is one pass over `n`; refining a `part` row visits only `lst`.
The entries cleared are the same as before, so the candidates, the order of tests and the answers are the
same. Only the search for subsumers is touched; the models are still checked by `Graph.check`.

User CPU seconds on the 14 profiling tasks, against a binary built from the parent source, outputs identical
and `dalitest` printing the same counts:

| task | before | after |
|---|---|---|
| EL 1493 | 5.37 | 3.41 |
| EL 9612 | 7.48 | 6.21 |
| EL 15793 | 8.30 | 7.41 |
| EL 8864 | 16.91 | 16.26 |
| DL 15944 | 4.47 | 3.45 |
| DL 9772 | 2.01 | 1.49 |
| DL 13762 | 14.41 | 14.30 |
| all 14 | 90.5 | 82.8 |

## Step 13 (v0.45.0): axioms indexed by the name they need

`perf` on the 0.43 binary showed `Graph.mayHoldS` at 15 percent of EL 2129 and the string hash behind it at
4 more. The first guess was `relevantSet`, the checker's filter of relevant axioms. It was only part of it:
the larger part was `fixDefs`, which repairs the labels of defined names after every candidate graph. For
each of the thousands of definitions it called `mayHoldS`, and for every node it filtered the whole list of
definitions again. Both ask "which axioms can this graph touch at all?", and the answer depends only on the
names that label its nodes.

`Dali/Index.lean` groups the axioms once, in `KB.prep`, by a name their left side needs (`guardOf`; none for
disjunctions, restrictions, nominals). A check reads the groups of the names in the graph, and the small rest
that needs no name. Inclusions whose left side is a single name are returned as they are; the others and the
definitions are filtered with `mayHoldS` as before. The proof obligation is coverage only: `RelIdx.gciCover` and
`defCover` say that every axiom a graph can make relevant is among the candidates, and `checkIdx_sound`
derives `Graph.check K g = true` from `checkIdx K ix g = true`, because an axiom that `mayHold` excludes holds
at every node (`holds_of_mayHold`). The checker `Graph.check` and `check_sound` are untouched. `fixDefsI`
uses the same index outside the checker; the live definitions are sorted back into their original order, so
the labels, and the graph, are exactly those of `fixDefs`.

Measured, user CPU seconds, minimum of three runs, against a binary built from the parent commit, outputs
identical on all 14 tasks, `dalitest` printing the same counts:

| task | before | after |
|---|---|---|
| EL 8864 | 15.76 | 7.25 |
| EL 2129 | 6.39 | 3.65 |
| EL 9612 | 6.12 | 3.84 |
| EL 1493 | 3.42 | 2.41 |
| EL 4655 | 1.49 | 1.00 |
| DL 9772 | 1.50 | 1.02 |
| DL 15944 | 3.45 | 2.87 |
| DL 6817 | 6.04 | 7.13 |
| all 14 | 85.2 | 69.1 |

Things that went wrong on the way, kept because each cost time:

- The first version used the index only on the second-chance path of the search: the common path still called the
  plain `verdict?`, found by reading the diff before the commit. Using it everywhere took the total from 13 to 19
  percent, and then `Kin.lean` stopped building, because `decide` proofs run `isSubI` and the kernel cannot reduce
  hash maps. The kernel keeps the plain `verdictI` and `ofI?`; `implemented_by` swaps in the indexed versions.
- Measuring on a loaded machine: two runs gave -2 percent and -12 percent for the same code. Repeat three times,
  take the minimum, and compare against the parent binary built in the same session.
- Walking the labels of a graph and looking each up in the index is slower than scanning when the graph has more
  names than the index has keys; `keyedCands` walks the smaller side. Filtering candidates again with `mayHoldS`
  doubled the hash lookups for inclusions with a single name on the left, so those are returned unfiltered.
- DL 6817 got 18 percent slower and it took five experiments to see why. The code paths were not the cause:
  a build in which the new fields of `Prep` are built but never read was slower too, a build that only links the new file was not, and a build of the parent with one
  unrelated field in `Prep`, an array of lists of the size of the index (6.05 s to 7.55 s). Live data of that
  size in the prepared knowledge base makes `Graph.related` slower on this ontology, which has a large
  ABox; the profile showed all the extra time in that one function, with the same number of tests and models.
  Moving the new code to its own file, and building the tables without copying the hash map at each insert, changed
  nothing. The effect is kept and recorded rather than explained.
