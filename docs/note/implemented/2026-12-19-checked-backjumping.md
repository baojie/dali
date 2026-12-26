---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: stage 2: the DL'98 timeouts
---

# Note: Backjumping that rebuilds the refutation and replays it through the checker

Status: implemented

Version: v0.9.0 (77ef931)

## Problem

13 DL'98 ontologies timed out because search backtracked chronologically (7130 rule proposals for one bike1 concept).

## Decision

Dependency labels are search-only. After a jump the refutation is rebuilt as a tree of existing
actions and checked against the initial graph (`Refutation.check_sound`, `runJump_sound`). `exec`
and `run_sound` are unchanged. See [design.md](../../design.md), v0.9.

## Alternatives

| Alternative | Why not |
|---|---|
| Trust the dependency labels and skip branches directly | A label bug could then certify a false "unsatisfiable" |
| Semantic branching or refutation reuse instead or in addition | [Rejected as default](../rejected/2026-12-18-semantic-branching.md) |

## Consequences

- Found during the work: skipping a branch that allocated nodes broke later node numbers (rebuild
  renumbers them); a duplicate fact arriving by merge replaced a shorter dependency set with one
  containing the merge decision (the shorter one is now kept).
- The benchmark runner omitted names that occur only in parent or child lists of the expected tree,
  which showed up as false disagreements on bike1 once it finished
  (design.md says 21 of 55 entries, CHANGELOG 0.9.0 says 34 of 55; not resolved here).
- 21 of 31 within 300 s; the target of 28 was not met. The bike1 probe fell from 7130 to 267 proposals.

## Sources

[design.md](../../design.md) v0.9; CHANGELOG 0.9.0; development logs of 2026-12-19. Written after the fact on 2026-12-25.
