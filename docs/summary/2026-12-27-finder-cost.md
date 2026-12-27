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

## What it means

- One quadratic rule was the only large single cost. What remains in the ∀ rule is spread over many
  short list walks (labels of up to 38 concepts, degrees up to 92): caching, cursors and hashing each
  cost about what they save.
- The growth per step with the number of facts is still unexplained. Counters inside the finder were
  optimized away by the Lean compiler (closed terms hoisted, unit calls removed); uprobes on the
  binary failed on this kernel. L0 needs a counting method that survives compilation, e.g. counters
  returned through the result of `findStep`.
- The finder alone will not close the gap to HermiT on these modules: even a finder at zero cost
  leaves the group tests and the subsumption phase. The next step is the representation (L1:
  numbered concepts, an index of the graph's facts kept across steps), not more caching on lists.
