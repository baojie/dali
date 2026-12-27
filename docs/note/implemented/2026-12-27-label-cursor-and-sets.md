---
created: 2026-12-27 10:20 -0800
author: baojie
issue: -
context: roadmap 3.6 (L1), the subsumption phase of ore_ont_5502
---

# Note: a cursor per node for the local deterministic rules, and labels as hash sets

Status: implemented

Version: v0.53.0

## Problem

ore_ont_5502 (5,950 axioms, 2,257 subsumption tests) spends 42 % of its run comparing concepts, most
of it in label membership tests of the rule finder. The local deterministic rules (⊓, lazy unfolding,
Self, the domains of ∃ and ≥) look at every concept of a node's label each time the node is visited
again, and for each one test whether its consequences are already in the label: label size times
consequences times label size, for a node that changed by one concept. Cheaper comparisons did not help
(`note/rejected/2026-12-27-concept-equality.md`).

## Decision

`FState.locC` keeps, for each node, how many of the first concepts of its label these rules have
nothing left to do for. They depend only on the node's label and its edges to itself, and along one
path of the search both only grow; a merge rebuilds the view and resets the cursors. So a concept
before the cursor stays done, and the rules start at the cursor. They find the first concept with
something to do, as before, so the search makes the same steps. `scanC` is `scan` with the cursor;
without memoization (kernel proofs) the cursor is 0 and the rules see the whole label.

The remaining membership tests (the clash rule, `trueIn` and `falseIn` for disjunctions, the ∀ rule)
read the label from `FState.labS`, a hash set per node kept next to the view: `refresh` inserts each
new fact once and rebuilds the sets when it rebuilds the view. The hash looks at the first four levels
of a concept (`Concept.hashUpTo`). `trueIn` and `falseIn` take the membership test as an argument;
without memoization it is the list.

Search code only; nothing new to prove.

## Alternatives

| Option | Why not |
|---|---|
| A cursor for the ∀ rule along the edges of a node | Measured on ore_ont_960, no gain (`note/rejected/2026-12-27-finder-memoization.md`); the ∀ rule depends on neighbors, which are not covered by one cursor |
| Hash sets built from the label at each visit (tried earlier the same day, for labels of 24 or more) | Building the set cost more than it saved on ore_ont_960 (`note/rejected/2026-12-27-finder-memoization.md`); kept in the state, each fact is hashed once |
| Numbered concepts and bit sets for labels (roadmap L1) | The larger change; these two remove most of the repeated work without it |

## Consequences

- ore_ont_5502: 202 s (v0.52.0) to 151 s with the cursor, to 93 s with the hash sets as well,
  byte-equal output. ore_ont_960 unchanged within the noise (121.8 to 125.4 s against 120.6 to 123.5 s).
- The cursor alone, beside v0.52.0 on ORE 2015 DL up to 10,000 axioms at 300 s: 150 against 148.
