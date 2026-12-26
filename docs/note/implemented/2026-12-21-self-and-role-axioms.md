---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Stage 5: the remaining role axioms of SROIQ
---

# Note: only Self and disjoint roles enter the kernel; the other role axioms reduce to them

Status: implemented

Version: 0.14.0, 73f99a0

## Problem

Self, reflexive, irreflexive, asymmetric, disjoint, top and bottom roles were unsupported.

## Decision

`Concept.self` and `RBox.disj` are the only new notions; the rest are encodings (table in
[design.md](../../design.md), "Stage 5, part 3"). The top role is a symmetric, transitive role with
⊤ ⊑ ∃u.{o} for a fresh name, so it needs no semantics of its own. A third unraveling
(`toGraphUnroll`, cycles of at least three nodes) builds models that irreflexive and asymmetric
roles accept.

## Alternatives

| Alternative | Why not |
|---|---|
| A built-in universal role in the semantics | The nominal encoding is equivalent and leaves the kernel alone. |
| Run the three-fold unraveling for every KB | On the random SHOIQ group it accepted no further case and made the group four times slower; it runs only with Self or disjoint roles, up to 300 nodes. |

## Consequences

Approved 226 (from 208); tasks passing through both readers 47 (from 14). 2,700 random comparisons
without a disagreement; up to 2% unknown in the asymmetric group (endless path plus ≤1).
Later the anchor nominal of the top role turned out to be costly on real ontologies, and 0.35.0
drops trivial uses of it in the readers.

## Sources

Commit 73f99a0, CHANGELOG 0.14.0 and 0.35.0, design.md. Written after the fact on 2026-12-25.
