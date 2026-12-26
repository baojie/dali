---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: adding inverse roles (SHI) and number restrictions (SHIQ)
---

# Note: Completion graph with checked steps, merging as a two-way branch

Status: implemented

Version: v0.3.0 (4519887), v0.4.0 (796cb1f)

## Problem

The v0.2 reasoner recursed node by node. With inverse roles a child can add concepts to its parent
after the child is built, which that recursion cannot express.

## Decision

The state is the whole completion graph; one checked action is applied per step, with global
backtracking. `run_sound` holds for any rule finder. In v0.4 the node merge for ≤ is a branch
(merge, or record that the two nodes differ) that copies facts and deletes nothing, so its proof is
short. Two unravelings are tried for counter-models and the checker keeps whichever passes. See
[design.md](../../design.md), v0.3 and v0.4.

## Alternatives

| Alternative | Why not |
|---|---|
| Keep the recursion and let children send concepts back to the parent | Inside a ⊔ branch the sent concept holds only in that branch; soundness became unclear |
| Textbook merge (relabel, redirect edges, prune subtrees) | Much harder to prove; deletion only matters to the unproved rule finder |

## Consequences

- Errors found by random tests, none of which produced a wrong answer: the inverse of a transitive
  role was not treated as transitive (17 models failed the check); the ≥ rule missed existing
  pairwise distinct neighbors with a greedy choice and kept creating nodes; ∀⁺ does not propagate
  through ≤0, so number restrictions must be on simple roles (not checked by the code).
- About 0.5% of random SHIQ inputs stay "unknown" (no finite model is found).

## Sources

[design.md](../../design.md) v0.3 and v0.4; CHANGELOG 0.3.0 and 0.4.0. Written after the fact on 2026-12-25.
