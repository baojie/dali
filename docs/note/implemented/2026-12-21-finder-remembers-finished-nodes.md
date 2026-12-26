---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: DL'98 bike ontologies still timing out
---

# Note: the rule finder remembers which nodes have nothing to do

Status: implemented

Version: 0.19.0, 8e1142d

## Problem

Sampling `bike5` showed two thirds of the time in concept comparison: every step rescanned all
labels, although a step usually touches one node.

## Decision

`FState` marks nodes where a scan found nothing and clears the marks of touched nodes. The finder
returns the same action as before. The marks need no proof: a wrong one only leads to a failed
model check or a longer search. `isSatI` and `isSubI` take `memo := false` for kernel proofs.
See [design.md](../../design.md), "A finder with memory".

## Alternatives

| Alternative | Why not |
|---|---|
| Use the memory in kernel proofs too | The kernel reduces array updates slowly; the example theorems did not finish. |

## Consequences

`bike5` to `bike9` finish: DL'98 30 of 31 (target 28). `bike4` 238 s to 33 s. Equal random counts
and equal test numbers confirm the same actions.

Trap: a first measurement showed almost no speedup because the build had not replaced the binary.
Failed or skipped builds that leave an old binary invalidated timings several times during these
versions; stop the script when the build fails before trusting a number.

## Sources

Commit 8e1142d, CHANGELOG 0.19.0, design.md, and the agent session record. Written after the fact on 2026-12-25.
