---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: wine: ordering ∃r.{o} against disjunctions
---

# Note: apply every ∃r.{o} before open disjunctions from the start of the search

Status: rejected: it made SWEET seven times slower

## Problem

In wine the conflicting ∃r.{o} was applied last, and its successor exists already, so applying it
early looked free.

## Decision

Applying all of them first was measured and dropped. In SWEET most goals need no search. The order
now changes only after the first conflict ([conflicts first](../implemented/2026-12-21-conflicts-first.md)).

## Alternatives

| Alternative | Why not |
|---|---|
| Early only after a conflict | Adopted. |

## Consequences

An ordering heuristic that helps one hard input must be measured on the many-goals inputs too.

## Sources

design.md, "Conflicts first", and the agent session record. Written after the fact on 2026-12-25.
