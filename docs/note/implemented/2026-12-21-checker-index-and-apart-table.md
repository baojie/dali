---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: wine and Galen: large TBoxes
---

# Note: index the TBox in the checker and keep different individuals out of labels

Status: implemented

Version: 0.21.0, d5d6988

## Problem

The checker scanned the whole TBox at each lazy unfolding. wine has 33,662 inclusions {a} ⊑ ¬{b}
(832 different pairs over 53 individuals), which made every label long.

## Decision

`TB.tab` holds axioms in buckets by trigger hash; `TB.Sound` covers the buckets. With 500 or more
such pairs the finder keeps them in a table and adds ¬{b} only at a node that carries both. See
[design.md](../../design.md), "Indexes".

## Alternatives

| Alternative | Why not |
|---|---|
| Table for every KB | Below 500 pairs copying them into labels is cheaper. |
| Index in kernel proofs | Kernel proofs leave it empty and scan the list, as before. |

## Consequences

Extracredit 14 (from 13), SWEET 4 s to 1 s. An error found before release: `hash.toNat % n` is often
a big-number division, which made `WebOnt-description-logic-502` go from about 7 s to 21 s. It was
first blamed on parallel load; profiling showed the division. Reduce hashes as machine words
(`slot`).

## Sources

Commit d5d6988, CHANGELOG 0.21.0, design.md, and the agent session record. Written after the fact on 2026-12-25.
