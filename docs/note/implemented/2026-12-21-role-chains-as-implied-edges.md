---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Stage 5: role chains (the R of SROIQ)
---

# Note: role chains add checked implied edges instead of automata

Status: implemented

Version: 0.13.0, cc887a6

## Problem

r₁ ∘ … ∘ rₙ ⊑ t was unsupported.

## Decision

`Act.chain` names a path, `exec` checks each step and the axiom, and adds the t edge. Only
`addEdge_inv` and `path_sound` are new in the soundness proof. KBs without chains take the old
route. Blocking additionally compares the ∀ constraints over links to non-descendants
(`View.links`). See [design.md](../../design.md), "Stage 5, part 2".

## Alternatives

| Alternative | Why not |
|---|---|
| Compile chains into automata and expand ∀ through their states (usual in SROIQ reasoners) | The states need names of their own and a proof that adding them preserves the consequences of the KB. |

## Consequences

Approved 208 (from 200), no wrong answer. Comparing `View.links` lowered unknowns from 9 to 2 in
1,500 random cases with a three-role chain. Partial progress along chains of three or more roles is
not recorded, so a bad fold can still happen; the model check rejects it and the answer is
"unknown". Regularity and simple roles are not checked: soundness does not depend on them, but such
inputs may run out of fuel.

## Sources

Commit cc887a6, CHANGELOG 0.13.0, design.md. Written after the fact on 2026-12-25.
