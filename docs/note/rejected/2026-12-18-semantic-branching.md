---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: tuning search on DL'98
---

# Note: Semantic branching (and reuse of closed refutations) by default

Status: rejected: no ontology newly finished, and semantic branching made random-test answers worse

Version: tried before v0.7.0 and again in v0.9.0 (77ef931); kept as disabled options

## Problem

Chronological backtracking made several DL'98 ontologies time out.

## Decision

Semantic branching adds the negation of the left alternative to the right branch. Reuse of closed
refutations replays the left refutation on the right. Both exist in `searchJumpWith`, off by default.
See [design.md](../../design.md), v0.7 and v0.9.

## Alternatives

| Alternative | Why not |
|---|---|
| Enable semantic branching | v0.7: halved the slowest `bio` tests but finished no new ontology and would change baselines. v0.9: random SHIQ went from 2792/200/0/8 to 2790/200/1/9 and that group took 160 s instead of 0.8 s |
| Enable refutation reuse | Same counts, but DL'98 finishes the same 21 and the bike1 probe takes the same 267 proposals |
| Dependency-directed backjumping | Adopted instead: [note](../implemented/2026-12-19-checked-backjumping.md) |

## Consequences

- Re-measure before enabling either: later optimizations changed the search.

## Sources

[design.md](../../design.md) v0.7 and v0.9; CHANGELOG 0.9.0. Written after the fact on 2026-12-25.
