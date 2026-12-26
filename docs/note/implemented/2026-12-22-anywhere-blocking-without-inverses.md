---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: WebOnt 661: a graph made mostly of similar siblings
---

# Note: without inverse roles and chains, any earlier node with a larger label blocks

Status: implemented

Version: 0.24.0, d3cc516

## Problem

Ancestor blocking expands many siblings with nearly the same label. Without inverse roles nothing
travels from a node back to its predecessor, so ancestry is not needed.

## Decision

`Blocking.sub` (chosen by `KB.blocking`): an earlier node whose label contains the label of j blocks
j. A blocked node kept as a copy (`toGraphCopy`) gets only the successors its own label asks for.

## Alternatives

| Alternative | Why not |
|---|---|
| Copy all edges of the blocker (the first attempt) | Extra edges brought in domain axioms the copy did not satisfy; the model check rejected the models and 11 DL'98 hierarchies had undecided entries. |
| Use it with inverse roles or chains | Not valid there as argued above; those KBs keep the earlier blocking. |

## Consequences

The random tests all used inverse roles and so did not catch the error; a comparison of the two
blockings on KBs without inverse roles was added (3,000 KBs, no disagreement, no unknown).
About 110,000 steps were also compared with blocking computed from scratch.

## Sources

Commit d3cc516, design.md, and the agent session record. Written after the fact on 2026-12-25.
