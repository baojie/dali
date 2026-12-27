---
created: 2026-12-27 15:30 -0800
author: baojie
issue: -
context: roadmap 3.6 (L1), the DL ontologies up to 10,000 axioms that still time out
---

# Note: the new entries of a step without counting the lists

Status: implemented

Version: v0.55.0

## Problem

Profiles of the ten DL ontologies up to 10,000 axioms that time out with v0.54.0 showed, on three of
them (ore_ont_1603, 3231, 2313), 17 to 20 % of the run in `List.length`: `CG.delta` and
`FState.refresh` find the entries a step put in front of the facts, edges and inequalities by
comparing the lengths of the lists before and after, for every step other than a single new fact.
Another 5 % was `CG.nomTwice`, a pass over all facts at every step once a nominal is at two nodes.

## Decision

- `newPrefix l' l` is `l'.take (l'.length - l.length)`. Compiled code (`implemented_by`) walks l'
  until the rest is l itself in memory; then the rest is the same list, so the entries walked are the
  same prefix. If l is never met it counts. `CG.delta` uses it, and `refresh` keeps the last lists
  (`FState.fl`, `FState.el`) to count the new entries with it, except after a merge.
- `refresh` decides whether a nominal is at two nodes that are not gone from the nominal index
  (`FState.nomAt`) instead of the facts.

Search code and the bookkeeping of the learning search; `CG.delta` has no proofs about it.

## Consequences

- `List.length` is gone from the profile of ore_ont_1603. ore_ont_960 102 s to 99 s; ore_ont_5502
  unchanged; byte-equal output.
- ORE 2015 up to 10,000 axioms, 300 s, beside v0.54.0: the same result for every ontology, 3.0 % less
  time over DL, 2.2 % over EL. The three ontologies above still time out.
