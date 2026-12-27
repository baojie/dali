---
created: 2026-12-26 15:00 -0800
author: baojie
issue: -
context: ore_ont_960 spends most of its time in 2,078 satisfiability tests of single names; roadmap 3.6 step 1
---

# Note: group satisfiability tests, chosen by their measured cost

Status: implemented

Version: v0.48.0

## Problem

Classification first tests every name that no model has shown satisfiable yet. Each test is one
search and one check of the model by `Graph.check`. In ore_ont_960 (SWEET, 2,998 names) the tests start
from a pre-model with hundreds of individuals, so each one searches and checks a large graph: 2,078
tests took most of the 1,214 s. A name that occurs in the labels of any checked model is already known
to be satisfiable (`seen`), but a model of one name rarely shows many others.

## Decision

1. `satGroupFrom` (search only, `Dali/SHI.lean`) puts k names on k new nodes of one graph, the
   pre-model shifted by k (`CG.shiftBy`) or, without one, the graph of a test of ⊤, and searches once.
   The graph is kept only if `CModel.ofI?` checks it; then every name in its labels counts as
   satisfiable through `seen`, as before. A group whose search or check fails proves nothing and is split
   in two (`groupModels`), down to single names, which the ordinary test takes. No new proof: the
   answers still come from checked models.
2. Whether a group pays depends on the cost of a single test, which the structure does not predict.
   The classification loop measures it (`timed`, a clock read in IO around `IO.lazyPure`, compiled code
   only; the kernel sees 0) and tries a group of the next untested names after `wait` single tests.
   The group stays if its time per name it settled is under half the mean single test; then the next
   group is twice as large, up to 32. Otherwise the groups get smaller and the wait doubles.
3. `transStep` closes role chains through the adjacency rows on graphs of 30 nodes or more, as it
   already did for transitive roles: the ends of a path are found among the neighbors of each node,
   deduplicated at every step. Group graphs have hundreds of nodes, and `Graph.ends` scanned all nodes and
   all edges for each of them.

## Alternatives

| Option | Why not |
|---|---|
| Groups of 32 always, from the pre-model only | ore_ont_10702 37 s to 145 s and ore_ont_394 4.5 s to 10.5 s: single tests there are cheap, and the search on a graph with 32 roots costs more than 32 small searches |
| Groups of 32 always, also without a pre-model | ore_ont_13578 6 s to 279 s (51 s with the role-chain fix); ore_ont_3349 and 8641 time out |
| Choose by structure (nodes per name, axioms, nominals) | 10742 and 13578 have similar group graphs (7 and 13 nodes per name) and opposite outcomes; the difference is the fixed cost of a single test (180 ms against 6 ms) |
| Start from groups of 2, or never retry a size that failed | Tried: 13578 and 394 got slower (17.6 s, 9.4 s), and on 10742 an early failure kept the groups at 2 (138 s) |
| A fuel limit for group searches | Fuel bounds the depth of a branch, not the number of branches; the expensive groups are the ones that backtrack over many roots |

## Consequences

- ore_ont_960 1,229 s to 187 s, ore_ont_10742 160 s to 21 s, run side by side with v0.47.0, byte-equal output.
- ORE 2015 up to 10,000 axioms, side by side with v0.47.0: EL 158 and 158, DL 130 and 138 (nine new,
  eight of them SWEET modules; 16303, at 275 s with v0.47.0, now times out).
- Classification is no longer fully deterministic in its statistics: the choice of groups depends on
  measured time. The hierarchy does not, since every answer is a checked model or a proof.
- Remaining losses: ore_ont_3349 151 s to 287 s, 541 70 s to 118 s, 10702 37 s to 62 s, 394 4.4 s to 6.1 s. A traced run of 394 shows one
  group of 32 that took 9.2 s, likely a group with an unsatisfiable name, which makes the search
  backtrack over all the other roots.

## Sources

- Traces of group outcomes and of the decisions (group size, time, names settled, mean single test) on
  ore_ont_960, 13578, 10742, 10702 and 394, in builds not committed.
