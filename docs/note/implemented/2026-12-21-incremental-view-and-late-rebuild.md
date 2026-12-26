---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: wine and Galen: cost of one search step
---

# Note: update the graph view step by step and rebuild a proof once, at the root

Status: implemented (the late rebuild was removed from the main search in 0.24.0)

Version: 0.22.0, aff4bff

## Problem

Labels, neighbors, parents and blocking were recomputed from all facts at each step, and every
skipped branch rebuilt the proof (about 800 per jump in wine).

## Decision

`FState.refresh` appends new facts and edges to the old view and recomputes blocking only below
touched nodes; everything is rebuilt after merges, with role chains, and at the first ≤. Each step
records its numbering, so one rebuild at the root suffices; it is checked in full. See
[design.md](../../design.md), "Cheaper steps".

## Alternatives

| Alternative | Why not |
|---|---|
| Rebuild at every skipped branch | Kept only as the fallback when the late rebuild fails its check. |

## Consequences

Same answers. DL'98 total 624 s to 401 s; steps per second on wine and Galen about 3.5 times higher,
but the four hard tasks of the time still timed out: the search, not the step cost, was the limit.
`dalijumptest` compares the updated view with `CG.view` at every step.
0.24.0 replaced dependency labels and late rebuilding with conflict analysis.

## Sources

Commit aff4bff, CHANGELOG 0.22.0 and 0.24.0, design.md, and the agent session record. Written after the fact on 2026-12-25.
