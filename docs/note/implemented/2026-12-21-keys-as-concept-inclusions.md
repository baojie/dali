---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Stage 5: HasKey
---

# Note: HasKey becomes one concept inclusion per pair of named individuals

Status: implemented

Version: 0.16.0, 0794e07

## Problem

Keys apply to named individuals only, which description logic axioms do not express directly.

## Decision

`owl.expand_keys` in Python writes, for each pair of named individuals a, b, one inclusion that
forces {a} into {b} when they share the key values ([design.md](../../design.md), "Stage 5, part 5").
No Lean change. The W3C specification was checked on one point that affects soundness: names that
occur only in the conclusion are named individuals too, since they belong to the vocabulary of the
task.

## Alternatives

| Alternative | Why not |
|---|---|
| A key rule in the kernel | The finite expansion is exact and needs no new trusted code. The price is a quadratic number of inclusions. |

## Consequences

Approved 320 (from 309): the 11 new passes are all the tasks with keys. Keys in conclusions are
rejected. The translation is in the unverified reader, so proofs cover the expanded KB.

## Sources

Commit 0794e07, CHANGELOG 0.16.0, design.md. Written after the fact on 2026-12-25.
