---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: first optimization taken from established reasoners
---

# Note: Horrocks-Tobies absorption with checked moves

Status: implemented

Version: v0.6.0 (417597f)

## Problem

General inclusions with complex left sides put a disjunction on every node; backtracking over them made kernel proofs run out of memory unless the TBox was rewritten by hand.

## Decision

`Dali/Absorb.lean` follows the move order of Pellet's `absorbTerm` (ideas only, no code). A
heuristic proposes each move and `absorbRun` checks it. "Satisfiable" answers are still checked
against the original KB. See [design.md](../../design.md), v0.6.

## Alternatives

| Alternative | Why not |
|---|---|
| Keep rewriting TBoxes by hand | Does not scale past examples |
| Role absorption with any s below the inverse of r | Sound but loses r-edges: 8 random SHI models failed the check; s must be exactly the inverse |
| Always split disjunctions | One random SHIQ case timed out, since a clash then needed a combination of choices; a split is kept only if both halves absorb |

## Consequences

- The ABox example file went from 210 s and 7.4 GB to 7.2 s and 0.75 GB.
- Failed model checks moved (SHIQ 15 to 8, SHOIQ 16 to 19): absorption changes the shape of the graph.

## Sources

[design.md](../../design.md) v0.6; CHANGELOG 0.6.0. Written after the fact on 2026-12-25.
