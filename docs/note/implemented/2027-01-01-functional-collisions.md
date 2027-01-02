---
created: 2027-01-01 22:46 -0800
issue: 2569
context: ORE 14572 and 9724
---

# Stop work on rejected contexts

Status: implemented

Version: v0.68.0

## Problem

Closing millions of edges before testing global functionality delays
the first useful graph on large TBoxes with inverses and transitivity.

## Decision

For a positive EL projection with no bottom or nominals, contexts other
than bottom survive as distinct graph nodes. In the unrestricted attempt
with inverses and transitivity, abandon the graph when a global functional
role already has two distinct surviving targets. In restricted saturation
without nominals, skip work from an excluded context, except for propagating
bottom back to predecessors. A later incoming edge also tests its target.
Only a checked graph provides evidence. No checker change.

## Alternatives

| Alternative | Why not |
|---|---|
| Merge the targets globally | They may refer to different objects for different sources. |
| Drop all work on bottom | Predecessors would keep requests for a removed witness. |
| Apply the one-role compact construction | The conjunctions on the left require propagation through fillers. |

## Consequences

Exclusion can leave many tests for the tableau. The two target
classifications still exceed the time limit.

## Sources

[Measurements](../../summary/2027-01-01-functional-collisions.md)
