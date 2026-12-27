---
created: 2026-12-27 10:00 -0800
author: baojie
issue: -
context: roadmap 3.6, the pre-model search of the SWEET modules (ore_ont_960) after v0.50.0
---

# Note: memoizing more of the rule finder for large pre-models

Status: rejected

Version: none (measured on v0.50.0)

## Problem

On ore_ont_960 the pre-model search (1,156 to 1,480 nodes) takes about 45 s of the 168 s of the run.
A call-graph profile puts 80 % of it in `findAwake`: ∀ along the edges of a node (in the deterministic
scan) about 26 %, the ≤ rule about 22 %, `CG.has` in `exec` 7 %, `List.length` in `CG.delta` 4 %. The
≤, ∃/≥ and NN rules visit every awake node at every step; the clash and deterministic scans are
memoized per node but rescan a whole node, with all its neighbors' labels, when the node or a neighbor
changes.

## Decision

None of the following is kept; the finder stays as in v0.50.0.

## Alternatives

| Change | Pre-model of ore_ont_960 (v0.50.0: 44.7 s) |
|---|---|
| ≤, ∃/≥ and NN through `scan`, reset when a node, a neighbor or the blocking state changes | 43.2 s |
| plus: a list of changed neighbors per node, so a node that did not change rechecks only ∀ and ≤ for them | not measured alone; with the next two, 48.8 s |
| plus: hash sets for labels of 24 or more concepts in the clash and deterministic scans (a hash of the first four levels of a concept) | (with the others) 48.8 s |
| plus: ∀r.⊥ counts as false at a node with an r-neighbor, so domain absorption's ∀r.⊥ ⊔ C tries C first | (with the others) 48.8 s; total run 166.6 s against 168.0 s |

On top of the nominal index that was kept (`note/implemented/2026-12-27-nominal-merge-index.md`,
pre-model 34.0 s against 41.9 s for v0.50.0), each measured beside v0.50.0:

| Change | Pre-model of ore_ont_960 |
|---|---|
| A resume point per node for ∀ along its edges | 33.2 s |
| Rule caches kept across a merge, cleared only at the two merged nodes and their neighbors | 33.8 s |
| The role closure of an edge, and the transitive roles in it, computed once per edge in the ∀ rule | 33.0 s |
| The ≤ and ∃/≥ rules evaluated only when the rules before them find nothing | 34.2 s |
| The nominal index kept in `FState` and used also when an ∃r.{o} edge looks for the node of o | 34.1 s |

All outputs were byte-equal to v0.50.0. The labels are short (at most 38 concepts) and the degrees small
(at most 92), so the hash sets cost more than they save.

## Consequences

- The cost is per step: about 50,000 steps, 0.2 ms each at first and 1.2 ms each at 11,000 facts with
  the same 1,156 nodes. It grows with the facts, which points to work over all facts or all labels per
  step, not to one rule.
- The first runs compared total times (168 s), in which a change to a 45 s phase is within the noise of a
  shared server; the pre-model has its own timer in the measurements above.
- Next: count steps, rule applications and nodes visited per rule (roadmap L0) before changing the
  finder or the representation of `CG` (L1).

## Sources

- perf with DWARF call graphs on the pre-model phase of ore_ont_960; traces of steps, branches and clashes,
  in builds not committed.
