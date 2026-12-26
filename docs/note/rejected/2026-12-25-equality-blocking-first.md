---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: why ore_ont_541 did not classify
---

# Note: Equality blocking first, anywhere blocking and label fingerprints

Status: rejected: DL'98 bike models fail the check, so the search runs twice

## Problem

In ore_ont_541, ⊤ ⊑ ≤1 r makes every node use pairwise blocking, with blockers only among ancestors (CellularComponent: 547 nodes).

## Decision

Tried: use equality blocking first and fall back to pairwise blocking when the folded model fails the check; look for blockers among all earlier nodes in that run; compare a hash of each label before comparing labels.
The fallback keeps soundness, since a model is accepted only by the checker.

## Alternatives

| Alternative | Why not |
|---|---|
| Choose pairwise blocking node by node (only where the node has ≤ q and its parent is a q-neighbor) | 541 became four times slower (about 50 to 190 billion instructions); the condition is not yet right |
| Precompute the links of all candidate blockers | slower: links were only needed when labels were equal; removed |
| Ship only the label fingerprint | it cut about 30% of instructions on 541 within this experiment; it was held back with the rest, and its effect alone on other workloads was not recorded |

## Consequences

- Gain: CellularComponent 184 nodes, about 13 s, and all of 541 classified for the first time, in 251 s under load (over the competition's 180 s).
- Cost: DL'98 bike3 38.8 to 54 billion instructions; on a heavily loaded machine DL'98 went from 29 passes to 27 and 2 timeouts.
- The patch is kept outside the repository. To revisit: a test that says before the search when pairwise blocking is needed.

## Sources

`docs/2026-12-24-roadmap.md` item 1.5 cause 3, `docs/report/dali.tex` (draft, uncommitted), agent session logs. Written after the fact on 2026-12-25.
