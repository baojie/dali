---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: running the DL'98 TBox benchmark
---

# Note: KRSS reader and classification with evidence on every edge

Status: implemented

Version: v0.7.0 (babfe10)

## Problem

No external benchmark had been run, and a hierarchy printed by a classifier carries no evidence by itself.

## Decision

Every subsumption has a proof and every non-subsumption a checked counter-model. Models already
found are reused to prune candidates. Per-query tables speed up the rule finder; `exec` is
unchanged. The data is fetched, not vendored. See [design.md](../../design.md), v0.7.

## Alternatives

| Alternative | Why not |
|---|---|
| Told subsumers and enhanced traversal | Left for later |
| Hash maps for the rule-finder tables | Lists keep kernel-checked examples reducible |
| Match the expected tree on `ckb-gcis` | The tree misses a provable equivalence; recorded as a data erratum |

## Consequences

- 18 of 31 ontologies within 300 s; time per tableau step on bike1 fell from 0.4 ms to 0.05 ms.
- Found on `bio`: an inclusion on a defined name must also be absorbed through unfolding, or models
  fail the check.
- KRSS names are case-insensitive and are upper-cased when read; some files are Latin-1.
- Concrete domains are only approximated in this reader.

## Sources

[design.md](../../design.md) v0.7; CHANGELOG 0.7.0; `tests/known-errata.md`. Written after the fact on 2026-12-25.
