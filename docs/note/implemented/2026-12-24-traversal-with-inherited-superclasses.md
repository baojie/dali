---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: planning fixes for the ORE timeouts
---

# Note: Classification order with inherited superclasses

Status: implemented

Version: v0.29.0 (843d17a)

## Problem

Ontologies with many classes ran one subsumption test for every pair the models did not refute.

## Decision

`classifyCore` takes rows with few candidate superclasses first (high in the hierarchy), and in a row the most specific candidates first.
A proved a ⊑ b adds all known superclasses of b to a. This is the part of enhanced traversal that keeps every answer certified by transitivity; refutations still come from checked models.

## Alternatives

| Alternative | Why not |
|---|---|
| Full enhanced traversal (top-down and bottom-up search) | not built; the reason for stopping at this part is not recorded beyond that it keeps every answer certified |
| EL saturation | larger job, later in the plan |

## Consequences

- ore_ont_11316 needs 75 subsumption tests instead of 8,576.
- The speedups of v0.29.0 on ORE also include [the checker changes](2026-12-25-checker-skips-irrelevant-axioms.md) of the same release; they were not measured apart.

## Sources

`docs/design.md` (v0.29.0), CHANGELOG 0.29.0, commit 843d17a. Written after the fact on 2026-12-25.
