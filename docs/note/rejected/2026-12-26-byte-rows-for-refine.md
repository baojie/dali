---
created: 2026-12-26 05:17 -0800
author: baojie
issue: -
context: the GPU and vectorization survey ranked compact tables second; tried on the rows of refine
---

# Note: candidate rows of refine as byte arrays

Status: rejected: no measurable gain

Version: none (reverted before commit; recorded in 1ed7b3f)

## Problem

`cand` was `Array (Option (Array Bool))`, a boxed word per entry, 111 KB for a row of 13,861 names.
`docs/2026-12-25-gpu-literature.md` ranked compact bit or byte tables as the second most promising idea.

## Decision

Not adopted. The experiment made every row a `ByteArray` (one byte per entry) and left the loop of `refine`
unchanged.

## Alternatives

| Alternative | Why not |
|---|---|
| Keep `Array Bool` | It is what shipped until the sparse rows of v0.43.0 |
| Sparse rows | Adopted instead, see [the note](../implemented/2026-12-26-sparse-candidate-rows.md) |

## Consequences

User CPU over the 14 tasks 105.3 s to 104.1 s, outputs identical, per-task differences in the noise (EL 9612
8.56 s to 8.32 s, EL 8864 18.60 s to 18.86 s, DL 13762 14.48 s to 15.33 s). The loop is bound by the number of
iterations, not by memory traffic. Lesson: a smaller entry does not help a loop whose count is the problem.

## Sources

`docs/2026-12-25-profile-ore.md` step 11.
