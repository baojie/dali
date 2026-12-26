---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Seven WebOnt tests with numbers above 255, answered unknown
---

# Note: accept the checked model of the search that skips large numbers

Status: implemented

Version: 0.27.0, 15df9c6

## Problem

Since 0.26.0 a KB above the budget got a search without expansion, but only its refutation was used.

## Decision

A model from that search is accepted: `isSatI` returns `.sat` only after `Graph.check`, which fails
if an at-least restriction is unmet. At-least restrictions with data successors expand to 4,097, the
number of values `refute` enumerates, since data leaves take no rules. `greedyNeq` keeps only the
pairs among the nodes it looks at (I5.8-002: 24 s to 8 s). See [design.md](../../design.md), "Large
numbers".

## Alternatives

| Alternative | Why not |
|---|---|
| Raise the budget for all successors | Object successors cost n(n−1)/2 inequalities with merges and blocking; see [the dropped clash rule](../rejected/2026-12-24-single-clash-for-large-cardinalities.md). |

## Consequences

WebOnt 182, unknown 5; 909 has a model and became an [erratum](2026-12-22-confirmed-test-errata.md).
903, 904, 906, 907, 910 remain: [algebraic calculus](../proposed/2026-12-24-algebraic-number-restrictions.md).

## Sources

Commit 15df9c6, CHANGELOG 0.27.0, roadmap item 1, agent session record. Written after the fact on 2026-12-25.
