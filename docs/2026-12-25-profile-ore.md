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
