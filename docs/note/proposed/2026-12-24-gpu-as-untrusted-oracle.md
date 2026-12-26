---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: question whether a GPU could speed up the reasoner
---

# Note: GPU as an untrusted oracle (roadmap item 4)

Status: proposed

## Problem

Could a GPU speed up reasoning? Lean core has no GPU access, and soundness lives in the checker.

## Plan

Only as an untrusted component behind FFI whose output Lean still checks. Candidates: EL saturation as sparse matrix or bit set operations, batched refinement of candidate pairs, concept extensions on large graphs. The branching search does not fit.
The assessment asked for by the roadmap (a GPU against CPU measurement on a large EL TBox, and a recommendation) is not done.
Interim reading from the profiles of 2026-12-25: do the CPU data structures first; what remained after v0.34.0 was search and bookkeeping on lists and small graphs, which a GPU would not help.

## Alternatives

| Alternative | Why not |
|---|---|
| Start with a GPU prototype | no profile existed at first; the profiles then showed CPU-side costs, including plain algorithmic ones |
| Reuse an existing Lean GPU project | a web search on 2026-12-25 (project descriptions, not verified) found FFI-based ones aimed at tensor workloads, with the GPU trusted; none for graph or bit set reasoning, and no Lean reasoner on a GPU |

## Acceptance

A measurement on the same input, with the check of the result included in the time.

## Risks

The Lean check stays on the critical path. ELK and Konclude are already fast on CPU for EL, so the gain may not justify an extra component.

## Sources

`docs/2026-12-24-roadmap.md` item 4, `docs/2026-12-25-profile-ore.md` ("Reading" and the summary), agent session logs. Written after the fact on 2026-12-25.
