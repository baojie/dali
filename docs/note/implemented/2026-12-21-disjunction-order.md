---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Performance work after the feature stages: DL'98 and OWL 2 timeouts
---

# Note: split the disjunctions that leave the least choice first

Status: implemented

Version: 0.18.0, ed8584a

## Problem

Disjunctions already true were split again, and trying an existential side first built successors
that needed successors.

## Decision

Evaluate nested disjunctions from the label, split those with a false side first, and try the side
that asks for no successor first (new checked step `brR`). If the finished graph gives no model,
search again in the plain order. See [design.md](../../design.md), "Search order".

## Alternatives

| Alternative | Why not |
|---|---|
| The new order without a second search | A few graphs found in the new order cannot be folded into a model; with the retry no random case went from an answer to unknown. |
| A bit-mask prefilter as a further speedup | See [rejected](../rejected/2026-12-21-bitmask-prefilter.md). |

## Consequences

`bike2` and `bike4` finish (DL'98 25 of 31), Approved 341 (from 332); 631 went from 14 s to 0.03 s
and 634 from a timeout to 0.03 s. Two of 24,000 random cases changed, unknown to a checked model.

## Sources

Commit ed8584a, CHANGELOG 0.18.0, design.md. Written after the fact on 2026-12-25.
