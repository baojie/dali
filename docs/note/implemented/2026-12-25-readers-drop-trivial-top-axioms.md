---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: ablating role axioms of slow ORE ontologies
---

# Note: Readers drop r ⊑ owl:topObjectProperty

Status: implemented

Version: v0.35.0 (61c18b9)

## Problem

Ontologies declare r ⊑ owl:topObjectProperty, which holds in every interpretation. Translating it brought the anchor nominal and the transitive universal role into every test.

## Decision

`drop_trivial_top` (`scripts/owl.py`, used by both readers) drops such inclusions and chains, and the inverse declaration of the top property when nothing else mentions it.
What is left has the same consequences for the other names. This is in the unverified readers, so it rests on that argument, not on a Lean proof.

## Alternatives

| Alternative | Why not |
|---|---|
| Handle the universal role more cheaply in the core | not tried; the reason is not recorded |

## Consequences

- ore_ont_13762: about 180 s to 54 s against v0.29.0, same hierarchy. The baseline is v0.29.0: the checker changes of v0.34.0 also speed up this ontology and were not separated.

## Sources

`docs/design.md` (v0.35.0, "Readers"), CHANGELOG 0.35.0, commit 61c18b9. Written after the fact on 2026-12-25.
