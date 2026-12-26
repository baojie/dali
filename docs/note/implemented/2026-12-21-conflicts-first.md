---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: wine: backjumps of about 800 branches
---

# Note: split the disjunctions of recent conflicts first

Status: implemented

Version: 0.23.0, f630570

## Problem

After a backjump the same unrelated disjunctions were tried again before the ones that mattered.
In wine nearly all conflicts came from ∃madeFromGrape.{o} against a ∀ that excludes o, applied after
about 1,000 disjunctions.

## Decision

`Refutation.splits` collects the splits a refutation used and `FState.note` puts them first. After
the first conflict, ∃r.{o} goes before open disjunctions. The front end drops trivial parts of
axioms. See [design.md](../../design.md), "Conflicts first".

## Alternatives

| Alternative | Why not |
|---|---|
| Apply ∃r.{o} early from the start | See [rejected](../rejected/2026-12-22-nominal-successors-first-always.md). |

## Consequences

`WebOnt-description-logic-501` 4.2 s to 0.2 s, 502 6.5 s to 0.2 s, 504 1.0 s to 0.1 s; passed OWL 2
tests together 34 s to 18 s. No outcome changed. wine still did not finish: the mean jump fell from
800 to 160 branches, and its conflicts repeated, which led to learning.

## Sources

Commit f630570, CHANGELOG 0.23.0, design.md, and the agent session record. Written after the fact on 2026-12-25.
