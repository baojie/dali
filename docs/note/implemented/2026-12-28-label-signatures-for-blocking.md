---
created: 2026-12-28 09:00 -0800
author: baojie
issue: -
context: roadmap L1 (B4), search on the types of a large ABox
---

# Note: label signatures for blocking

Status: implemented

Version: v0.59.0

## Problem

On the knowledge base of the types of one ontology, 98 % of the samples with a concept comparison came
from subset blocking: for each new node, a walk over the earlier nodes, each with a list inclusion of
labels.

## Decision

Each label has a 64-bit signature, one bit per concept by its hash, kept with the view. A node is a
candidate blocker only if the signatures allow it. The test is necessary for blocking, so the search
takes the same steps. The signature functions are `implemented_by` over reference versions that return
0, which refuses nothing, so the kernel never hashes.

## Alternatives

| Alternative | Why not |
|---|---|
| Blocking through the label hash sets | hashes the queried concept at every test (measured after v0.56.0) |
| Concept ids (roadmap L1) | still the plan; a larger change |

## Consequences

The model of the types of ore_ont_15635 is found in 97 s, not within 200 s before. No measurable
change up to 10,000 axioms.

## Sources

`docs/summary/2026-12-28-dl-large-first-cycle.md`.
