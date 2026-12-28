---
created: 2026-12-28 12:00 -0800
author: baojie
issue: -
context: roadmap D5, the satisfiability phase of large DL ontologies
---

# Note: probe the size of group satisfiability tests

Status: implemented

Version: v0.61.0

## Problem

Groups of names (v0.48) grew to 32 whenever a group cost less than testing its names one by one, and
never compared sizes. On several large ontologies 4 or 8 covered two to three times as many names in
the same time (ore_ont_10006 finishes with 4, reaches 9,216 of 29,612 names with 32); on a family of
ontologies up to 10,000 axioms 32 is clearly best and 4 does not finish.

## Decision

`classifyCore` ramps to 32 as before. After eight good groups it tries four groups a quarter of the
size (or four times, when below), and keeps the new size only if a covered name costs at least a
fifth less; after a refused trial the period doubles, up to 256. Sizes stay between 4 and 32. Only
the search changes: every model is still checked.

## Alternatives

| Alternative | Why not |
|---|---|
| A smaller fixed maximum | 4 to 8 lose on the ontologies where 32 is best (all six time out with 4) |
| Hill climbing by halves over eight groups | oscillates; 30 % slower where 32 is best |
| Probing by halves | the step from 32 to 16 gains little, so it never reaches 8 |
| A size from the node count of the group model | groups of 1,100 to 1,300 nodes cost 0.3 s on one ontology and 7 s on another |

## Consequences

The decision rests on wall-clock measurements, so which names share a model can differ between runs;
the hierarchy does not. One of the twelve trial ontologies (ore_ont_12012) was slower than with 32.
The factor 4, the fifth and the periods were chosen on 18 ontologies.

## Sources

`docs/summary/2026-12-28-dl-large-second-cycle.md`.
