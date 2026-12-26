---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: stage 4: last speed experiment before release
---

# Note: Hash index for the trigger rules

Status: rejected: the kernel could no longer check 9 examples

Version: not released (tried just before c960d10)

## Problem

Rule lookup over absorbed triggers is linear; DL'98 ontologies were still timing out.

## Decision

A hash index for trigger rules was tried and withdrawn before v0.11.0.

## Alternatives

| Alternative | Why not |
|---|---|
| Keep the hash index | Nine `decide` example theorems could no longer be verified |
| Keep list tables | Adopted; same reason as in v0.7 |

## Consequences

- Speedups in code that the kernel runs must be checked against the example theorems.
- Its effect on DL'98 was not recorded.

## Sources

Development log of 2026-12-21; [design.md](../../design.md) v0.7 on list tables. Written after the fact on 2026-12-25.
