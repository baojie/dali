---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: WebOnt 903 and 904: hundreds of successors
---

# Note: solve 903 and 904 with one proved clash over distinct neighbors

Status: rejected: building and checking cost about n⁴

## Problem

The plan was a clash "≤n r with n+1 pairwise distinct neighbors", distinct by a recorded ≠ or by
complementary labels, so that 500 successors would be built once instead of merged.

## Decision

Not pursued after analysis: with 500 successors the graph records about 125,000 inequalities, which
the finder and the checker search in lists, about n⁴ in total.

## Alternatives

| Alternative | Why not |
|---|---|
| Model builder along the counting equations, and counting certificates | Part of the [algebraic calculus](../proposed/2026-12-24-algebraic-number-restrictions.md). |
| Raise the expansion budget | Same quadratic inequalities and merges. |

## Consequences

A cheaper inequality representation would be needed before this idea is worth retrying.

## Sources

Roadmap, item 1 "Finding (2026-12-24)", commit 15df9c6. Written after the fact on 2026-12-25.
