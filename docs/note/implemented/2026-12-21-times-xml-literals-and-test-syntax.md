---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Stage 5: the last unsupported OWL 2 tasks
---

# Note: dates and times as instants with an optional zone, and OWL 2 reading rules

Status: implemented

Version: 0.17.0, 6b6b4de

## Problem

dateTime, XMLLiteral, finite patterns, and some OWL 2 reading rules were missing.

## Decision

A time is a rational instant with or without a zone; if one side of a comparison has no zone the
bound moves by 14 hours. XMLLiterals compare by canonical form, finite patterns are expanded. In
OWL 2 annotations carry no semantics; anonymous individuals in conclusions are read through the top
property. See [design.md](../../design.md), "Stage 5, part 6".

Errors found: (1) a first candidate made unrelated inputs much slower (`WebOnt-description-logic-631`
crossed the 15 s limit). The same inputs without data were slow too, so data handling was ruled out;
comparing the generated C showed that `Option Int` for the zone stopped the compiler from borrowing
arguments in concept comparison, about 35% slower. A dedicated `Zone` type fixed it. (2) A loosened
condition for anonymous individuals would have accepted shared ones; an explicit `root` parameter
and a test replaced it.

## Alternatives

| Alternative | Why not |
|---|---|
| `Option Int` for the time zone | About 35% slower on unrelated inputs, as above. |
| Ignore annotations in the OWL 1 runners too | OWL 1 gives annotations a meaning, so OWL 1 conclusions with them stay rejected. |

## Consequences

Approved 332 (from 320), Proposed 9 of 9, no unsupported Approved or Extracredit task left.
`Concept` comparison is the hottest function: check timings after any change to the syntax types
(the same trap returned in 0.26.0 with a regular expression field).

## Sources

Commit 6b6b4de, CHANGELOG 0.17.0, design.md, and the agent session record. Written after the fact on 2026-12-25.
