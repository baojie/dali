---
created: 2026-12-28 12:00 -0800
author: baojie
issue: -
context: roadmap D5, the satisfiability phase of large DL ontologies
---

# Note: role chains: one path per end, one neighbor list per node

Status: implemented

Version: v0.61.0

## Problem

The finder of chain steps enumerated every path of a chain or transitive role from every node and, for
**each path**, rebuilt the neighbors of the node: about degree to the fourth for a transitive role.
In one sampling window of ore_ont_10006 most samples were in this rule.

## Decision

`findAwake` keeps one path per end point (the first), and computes the neighbors once per node and
chain. A later path to the same node extends to the same ends, so the first missing edge, and with it
the step taken, is unchanged.

## Alternatives

| Alternative | Why not |
|---|---|
| Keep the implied edges up to date as edges are added | a change of the search state, not needed for this fix |

## Consequences

Smaller than the samples suggested: the large groups of that ontology went from 820 ms to 711 ms.
The rule still scans all awake nodes at each step.

## Sources

`docs/summary/2026-12-28-dl-large-second-cycle.md`.
