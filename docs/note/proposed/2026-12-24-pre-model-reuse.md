---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: planning fixes for TBoxes with nominals
---

# Note: Start satisfiability tests from the checked ABox model

Status: proposed

## Problem

When the TBox has nominals or data ranges, the ABox split does not apply and every test expands the whole ABox (ore_ont_13762: about 12 s per test at v0.28.0).

## Plan

Start each test from the checked model of K and add only what the new class needs (roadmap 1.5, item 2b, after Konclude).
A model found this way is checked as usual. A clash proves nothing, since the start model embodies choices, so the test is rerun from scratch.

## Alternatives

| Alternative | Why not |
|---|---|
| Runtime union of models | [rejected](../rejected/2026-12-24-runtime-union-of-models.md) |
| Extend the split theorem to nominals | no argument for it is recorded; data ranges would need a proof that merges equal values |

## Acceptance

Same answers on the ORE tracks, with fewer timeouts among the ontologies with TBox nominals.

## Risks

Little gain for unsatisfiable names and non-subsumptions that need different choices in the ABox.

## Sources

`docs/2026-12-24-roadmap.md` item 1.5 2b, `docs/design.md` (v0.28.0, "Not done"), agent session logs. Written after the fact on 2026-12-25.
