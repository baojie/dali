---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: I5.8 tests asking for 128 or more data values
---

# Note: clash ≥n r.C by counting the values, proved with the pigeonhole principle

Status: implemented

Version: 0.26.0, a8de6e6

## Problem

≥n over a data range made n successors and then looked for values; 20 values for 19 integers
already took minutes.

## Decision

`clashFew` closes a node when the data literals of C and the ∀ ranges allow fewer than n values
(`allValues`, proved complete by `allValues_mem`). KBs with numbers above 255 get one search that
leaves them unexpanded. `greedyNeq` uses a hash set in compiled code. See
[design.md](../../design.md), "Counting without successors".

## Alternatives

| Alternative | Why not |
|---|---|
| Make the successors and find values | Too slow, and the checker would verify n² inequalities. |
| Hash set in `greedyNeq` everywhere | The kernel cannot reduce it and the proofs in `Dali/Kin.lean` stopped working; the search without memo tables keeps the list. |

## Consequences

I5.8-001, 003, 004, 005 are decided. Errors on the way: the first repair for the kernel problem
rebuilt the set at every lookup in compiled code, which made I5.8-005 time out (3.35 s after the
fix; the value filter was suspected first). A case with 127 pairwise distinct nodes also needed an
early exit in `greedyNeq`.

## Sources

Commit a8de6e6, design.md, and the agent session record. Written after the fact on 2026-12-25.
