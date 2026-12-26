---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: stage 4: speed on real ontologies
---

# Note: Indexed model checker proved equivalent, and reuse of checked models

Status: implemented

Version: v0.11.0 (c960d10)

## Problem

Model checking was a visible cost on large models, and classification started a tableau even when an existing model already answered the question.

## Decision

From eight nodes on, `Graph.check` uses adjacency rows and bottom-up extensions, proved equal to the
direct evaluator for all graphs (`Graph.indexedCheck_eq`). Classification searches retained models,
proves direct subsumptions (`told?`) and may try an overlay of two models, which counts only if it
passes the checker. See [design.md](../../design.md), "Stage 4".

## Alternatives

| Alternative | Why not |
|---|---|
| Change the checker without an equivalence proof | The checker is what answers rest on |
| Trust merged models | The overlay is a heuristic; a failed check falls back to search |
| Cache satisfiability results across queries (in the plan) | Not part of this release; reason not recorded |

## Consequences

- The first version was slower than the direct checker: the generated code rebuilt the whole array
  at every lookup. Storing the array explicitly fixed it.
- The eight-node threshold affects cost only. Overlay limits: 64 definitions plus inclusions, 16
  nodes (basis not recorded).
- DL'98 added uml-2 and fss-gcis. Galen still timed out; search, not parsing, dominates.

## Sources

design.md "Stage 4"; CHANGELOG 0.11.0; development logs of 2026-12-20. Written after the fact on 2026-12-25.
