---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: The one OWL 2 DL feature still missing after 0.26.0
---

# Note: support owl:topDataProperty

Status: proposed (open, lowest priority)

## Problem

It relates every individual to every data value. A Dali model has only the values it needs, and
quantifiers over this property are statements about whole data ranges.

## Plan

Needs its own design and proofs; none yet. Roadmap item 5.

## Alternatives

| Alternative | Why not |
|---|---|
| Encode it like the top object property | No encoding is recorded; the finite models do not contain all data values. |

## Acceptance

Tests written for it (the W3C suites have none) pass with checked certificates.

## Risks

New proofs about ranges for little practical use.

## Sources

Roadmap item 5, design.md v0.26.0. Written after the fact on 2026-12-25.
