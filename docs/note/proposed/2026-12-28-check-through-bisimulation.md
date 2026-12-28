---
created: 2026-12-28 09:00 -0800
author: baojie
issue: -
context: ABox abstraction
---

# Note: check an unfolded model through its map to the small one

Status: proposed

Version: none

## Problem

The unfolded models of large ABoxes have up to 750,000 nodes; checking them dominates or does not end
(hubs, see `../rejected/2026-12-28-full-check-for-unfolded-models.md`).

## Plan

Every node of the unfolded graph has a node of the small graph it was copied from. If this map is a
bisimulation (each edge maps to an edge, each edge of the image comes from an edge, in both directions
for inverse roles) and number restrictions are preserved (counted successors map injectively), then
every concept holds at a node exactly where it holds at its image. Prove this once; then a check is:
the small graph is a model of the TBox, the map satisfies the conditions, and each assertion holds at
its individual. Linear in the unfolded graph.

## Alternatives

| Alternative | Why not |
|---|---|
| A faster general check | still concept evaluation at every node |

## Acceptance

The check of ore_ont_4510 and ore_ont_15635 ends, with the same verdict as `checkLocal` on small cases.

## Risks

The back condition may fail where individuals of one type have different neighbors; then refinement of
the types is needed first.
