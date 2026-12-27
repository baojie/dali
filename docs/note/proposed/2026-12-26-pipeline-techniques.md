# CPU pipeline techniques as a guide for large ontologies

Status: proposed (roadmap 3.6, steps L0 to L8)

## Context

Classification is a long stream of similar, mostly independent jobs (satisfiability and
subsumption tests), each a loop of "find a rule, apply it, sometimes choose, sometimes undo".
A CPU pipeline faces the same kinds of loss: waiting on dependencies, wrong guesses, poor locality,
a serial part that bounds the speed-up. And it has the same safety shape as Dali: guess freely,
commit only what is verified.

## The comparison

| CPU technique | In the reasoner | Dali today | Step |
|---|---|---|---|
| Performance counters, CPI stack | time and counts per phase, what each stall costs | partial, by experiment patches | L0 |
| Caches, data layout, prefetch | per-node index, numbered concepts, bit sets | labels of all nodes in one list | L1 |
| µop and trace cache | reuse of an expanded successor or of its model | pre-model reuse, pseudo-models; no individual reuse | L2 |
| Branch prediction, branch target buffer | which disjunct to try first, from what worked before | structural order, recent conflicts first | L3 |
| Superscalar, out-of-order issue with a reorder buffer | many tests in flight, results merged in order | sliding window measured, not released | L4 |
| Speculation and squash | start a test whose answer an earlier model may still give; drop it then | happens in the experiment (at most 14% wasted tasks) | L4 |
| Pipelining of stages | check a model on another thread while the next search runs; squash on failure | search, check and merge in one sequence | L4 |
| Macro-op fusion | apply the deterministic closure of a name in one step | one rule per step | L5 |
| Scoreboard and wake-up logic | only nodes whose inputs changed are looked at | dirty and awake flags per node; blocking still recomputed widely | L1 (wake-up per concept) |
| Result forwarding | a model or clash from one test used by the next at once | known and possible subsumers, learned conflicts | L6 |
| SIMD | one machine word holds 64 candidate subsumers or nodes | not used | L1, L6 |

## Decision

Order the large-ontology work as: measure (L0), locality (L1), reuse (L2), prediction (L3),
parallel issue (L4), fusion (L5), fewer tests (L6), saturation (L7), other finders (L8).

## Alternatives that lost

- **Saturation first** (the previous order). It gains most on the largest ontologies, but how much
  depends on the share of Horn axioms in the failing ones, which has not been counted.
- **Parallelism first.** The measured bound for a whole run was 1.9 times while the rest stayed
  sequential, and the comparisons with other reasoners are per ontology on a shared machine.
- **GPU.** Assessed and rejected (`summary/2026-12-26-el-saturation-gpu.md`).

## What to watch

- L2 and L3 change which model is found, never whether an answer is right. They can change which
  tests end in time, in both directions: compare solved sets, not only totals.
- Lean data structures are updated in place only when not shared; an index kept across backtracking
  points may be copied at each write. Measure L1 on branching ontologies too.
- L4 must give the same output as the sequential run.
