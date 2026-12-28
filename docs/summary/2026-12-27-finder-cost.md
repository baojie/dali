# Summary: the cost of the rule finder in the pre-model search (2026-12-27)

Roadmap 3.6, L0/L1. Subject: the search for a first model ("pre-model") of ore_ont_960, one of the 33
SWEET modules among the DL timeouts (`2026-12-27-phases-of-dl-timeouts.md`), where it takes about 42 s
of a 167 s run with v0.50.0.

## What was measured

- About 50,000 steps on 1,156 to 1,480 nodes, 79 clashes, 2,600 branches, 206 nominal merges.
  The time per step grows from 0.2 ms to 1.2 ms as the facts grow, at the same number of nodes.
- perf (DWARF and frame-pointer call graphs): 80 to 85 % in `findAwake`, the unproved rule finder;
  the ∀ rule 25 to 37 %, the nominal merge rule about 22 %, `CG.has` in `exec` 7 %, `refresh` 6 to 10 %.
- In the group satisfiability tests that follow, the model check (`Graph.indexedCheckW`, 23 %) and
  the same finder loops dominate.

Every timing below is a pair run at the same time on the same server, with the pre-model timed on its
own (the whole run moves by several seconds between repeats).

## Results

| Change | Pre-model (s) | Kept |
|---|---:|---|
| v0.50.0 | 41.9 to 44.7 | |
| Memoize ≤, ∃/≥ and NN | 43.2 | no |
| plus pending neighbors, hash-set labels, ∀r.⊥ as false | 48.8 | no |
| Nominal merge: the nodes of each nominal in one pass | 34.0 (repeats 33.2, 33.4) | **v0.51.0** |
| plus a resume point for ∀ | 33.2 | no |
| plus rule caches across merges | 33.8 | no |
| plus role closure once per edge in ∀ | 33.0 | no |
| plus ≤ and ∃/≥ evaluated lazily | 34.2 | no |
| plus the nominal index kept in `FState`, also for ∃r.{o} | 34.1 | no |

v0.51.0 against v0.50.0 on ORE 2015 up to 10,000 axioms, 300 s, run side by side: the same status for
all 165 EL and 165 DL ontologies (EL 164 passed, DL 138 passed, no wrong answer), 0.9 % less time over
EL and 2.5 % over DL. The random-test counts and every conformance suite are unchanged.

## Second round: data values (v0.52.0)

A profile of the group tests (after the pre-model) put a third of their time in one list search. Read
by function name it looked like the lookup of a nominal's node for ∃r.{o}; indexing that, and making
the ≤ and ∃/≥ rules lazy, gave 158.7 s against 158.7 s. The C code of the hot function showed that it
builds `Act.valMerge`: the rule that merges two nodes with the same data value, which scanned all nodes
for every value of every node at every step. Indexed like the nominals (v0.52.0): ore_ont_960 160 s to
119 s, byte-equal. ORE 2015 up to 10,000 axioms, 300 s, beside v0.51.0: DL 138 to 148, none lost,
11 % less time over the 138 both finish; EL unchanged at 164. All regression suites unchanged.

## Third round: label membership (v0.53.0)

On ore_ont_5502 (2,257 subsumption tests, 202 s with v0.52.0) 42 % of the run was the derived equality
of concepts, from label membership in the finder. A pointer-equality shortcut and short names gave
nothing (`note/rejected/2026-12-27-concept-equality.md`). A cursor per node for the local rules gave
151 s; label hash sets kept in the state on top of it, 93 s; byte-equal, ore_ont_960 unchanged. Beside
v0.52.0 up to 10,000 axioms at 300 s: DL 147 to 150, none lost, EL 14.5 % less time. All regression
suites unchanged. The same hash sets built at every visit had lost on ore_ont_960 in the morning;
kept in the state, each fact is hashed once.

## Fourth round: the merge indexes again (v0.54.0)

Profiles of three DL timeouts over 10,000 axioms (ore_ont_9429, 2792, 443) with v0.53.0 showed the
v0.52.0 value index itself: rebuilt from all labels at every step, keyed by `reprStr`. Kept in the state
and keyed by a hash of the value: ore_ont_960 123 s to 103 s; up to 10,000 axioms beside v0.53.0 the
same results, DL 15.6 % less time. A 64-bit label signature in front of subset blocking made
ore_ont_960 slower (146 s) and was dropped. The three large ontologies still time out; their profiles
now show `CG.has` (linear in the facts, in `exec` and in backjumping), `List.length` in `searchLearn`,
and subset blocking. The first two are in proved code and need an index inside `CG` (roadmap L1).

## Fifth round: counting (v0.55.0)

Profiles of the ten DL timeouts up to 10,000 axioms with v0.54.0 differ: `CG.has` (up to 38 %),
`List.length` (up to 20 %), concept equality in the finder, the role closures of `Graph.roleB` (one
ontology, 54 %). Finding the new entries of a step without counting, and reading `nomTwice` from the
index: 3 % less time in DL and 2 % in EL up to 10,000 axioms, the same results; none of the ten is
solved.

## Sixth round: learned conflicts (v0.56.0)

`CG.has` on ore_ont_9540 came from the lookup of learned conflicts in the proved run, not from
`exec`. Confirming their facts in the label sets, and taking the ∃ of a label once per node for the
∀/∃ clash test: ore_ont_9540 is solved (DL up to 10,000 axioms 151), the other results the same.
Subset blocking through the label sets traded concept equality for hashing and was not taken; a
weaker concept hash (name tails, fewer levels) was slower (`docs/note/rejected/2026-12-27-cheaper-concept-hash.md`).

## What it means

- Two quadratic rules (nominal merges, data value merges) were the only large single costs; the
  second was worth more than every other change of the day together. A profile attributes time to
  compiled specializations, and their names do not say which rule they are: read the C code first.
- After them, the rest is spread out. What remains in the ∀ rule is spread over many
  short list walks (labels of up to 38 concepts, degrees up to 92): caching, cursors and hashing each
  cost about what they save.
- The growth per step with the number of facts is still unexplained. Counters inside the finder were
  optimized away by the Lean compiler (closed terms hoisted, unit calls removed); uprobes on the
  binary failed on this kernel. L0 needs a counting method that survives compilation, e.g. counters
  returned through the result of `findStep`.
- The finder alone will not close the gap to HermiT on these modules: even a finder at zero cost
  leaves the group tests and the subsumption phase. The next step is the representation (L1:
  numbered concepts, an index of the graph's facts kept across steps), not more caching on lists.
