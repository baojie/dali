---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: profile of the slowest DL task
---

# Note: ∃ and ∀ walk each adjacency row once

Status: implemented

Version: v0.34.0 (27a9854)

## Problem

`extensionB` took every neighbor of a node and called `related`, which scanned the same row again: degree squared per node, 49% of the time on ore_ont_13762.

## Decision

`exRow` and `allRow` visit each row entry once and test the role in its list of superroles; `exRow_eq`, `allRow_eq` and `extensionB_eq` are proved.
`extensionB` takes the adjacency table; `nbrs` and its lemmas were removed. `check_sound` is unchanged.

## Alternatives

| Alternative | Why not |
|---|---|
| Index the clash test or the relevant axioms first | other hot spots, each needing its own step; the KB-level index would change the interface of `check` |

## Consequences

- ore_ont_13762 86.7 s to 49.1 s; other profile tasks unchanged.
- Over the round v0.29.0 to v0.34.0, the 14 tasks went from 372 s to 144 s user CPU with identical answers.

## Sources

`docs/2026-12-25-profile-ore.md` step 5, commit 27a9854. Written after the fact on 2026-12-25.
