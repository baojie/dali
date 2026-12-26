---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: setting the ABox aside in ORE classification
---

# Note: Run-time union of ABox and TBox models, checked by Graph.check

Status: rejected: slower than classifying with the ABox, and fails on topObjectProperty

## Problem

Classifying without the ABox needs each TBox counter-model to be a counter-model of the whole knowledge base.

## Decision

Tried before the proof: build the disjoint union of the model of K and the TBox's models at run time and accept it only if `Graph.check` does.
A variant meant for TBoxes with nominals identified the node of each nominal, and nodes with the same data value, across the two parts.

## Alternatives

| Alternative | Why not |
|---|---|
| Prove the split once (`Dali/Split.lean`) | chosen: costs nothing at run time |

## Consequences

- Sound, but checking a union of about a thousand models was slower than not splitting: ore_ont_11316 went from 48 s to over 300 s.
- With `owl:topObjectProperty`, which every node reaches, the union needed a transitive closure and still failed the check.
- The variant for nominals was therefore also lost; TBoxes with nominals remain open.
- Lesson: a certificate that is re-checked at run time can cost more than the search it avoids.

## Sources

`docs/design.md` (v0.28.0, "Tried and dropped"), `docs/2026-12-24-roadmap.md` item 1.5 2a, agent session logs. Written after the fact on 2026-12-25.
