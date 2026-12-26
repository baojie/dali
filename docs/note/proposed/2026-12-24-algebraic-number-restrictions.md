---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Large cardinalities left after 0.27.0
---

# Note: an algebraic treatment of number restrictions

Status: proposed (deferred; open at 0.35.x)

## Problem

WebOnt 903, 904, 906, 907 and 910 need 500 to 60,000 elements and are answered unknown.

## Plan

Refutations as linear infeasibility certificates (Farkas) checked in Lean; models as types with
multiplicities and a proved checker for such compressed models. Roadmap item 1 has the per-test
analysis and the counting argument for functional roles with nominals.

## Alternatives

| Alternative | Why not |
|---|---|
| One proved clash rule | [Rejected](../rejected/2026-12-24-single-clash-for-large-cardinalities.md). |

## Acceptance

The five tests are decided with certificates checked by proved code; no suite regresses.

## Risks

A milestone of its own. 60,000 elements (907) may not scale even with a model builder.

## Sources

Roadmap item 1; commit 15df9c6. Written after the fact on 2026-12-25.
