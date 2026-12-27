---
created: 2026-12-27 09:50 -0800
author: baojie
issue: -
context: roadmap 3.6 (L1, concepts as numbers), the subsumption phase of ore_ont_5502
---

# Note: cheaper concept comparisons without numbering concepts

Status: rejected

## Problem

ore_ont_5502 (5,950 axioms, 2,397 classes) times out in its 2,257 subsumption tests. With v0.52.0, 42 %
of its run is the derived structural equality of concepts (`instDecidableEqConcept.decEq`), called by
label membership (`List.elem`) in the rule finder: the lazy unfolding rule (about 13 %), the data rule
(12 %), `trueIn` (10 %) and the ∀ rule.

## Decision

Neither cheap change helps; numbering concepts (roadmap L1) is the remaining way.

| Change | ore_ont_5502 |
|---|---:|
| v0.52.0 | 202.4 s, 204.8 s |
| A `DecidableEq Concept` instance that answers at once for the same object (`withPtrEqDecEq`); the kernel sees the structural one | 210.3 s; `decEq` still 42 % |
| Every IRI replaced by a short name in the task (no code change), so that atoms compare in a few bytes | 201.9 s |

So the comparisons are of different objects, and their cost is the walk over the concept trees, not
the strings at the leaves.

## Sources

- perf with frame-pointer call graphs on ore_ont_5502 with v0.52.0; the callers were identified in the
  C code of the specialized functions.
