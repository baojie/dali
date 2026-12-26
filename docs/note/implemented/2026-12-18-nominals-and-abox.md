---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: adding nominals (SHOIQ)
---

# Note: Nominals, ABoxes as inclusions, and nominal absorption

Status: implemented

Version: v0.5.0 (1ec18a5)

## Problem

Nominals were the next step toward SROIQ and also give ABoxes. The first ABox examples, proved by
the kernel running the reasoner, exhausted 30 GB of memory; one theorem used over 200 GB on a large
server without finishing.

## Decision

Assertions are written as inclusions ({a} ⊑ C, {a} ⊑ ∃r.{b}). Nodes sharing {a} are merged
without branching. Inclusions with a nominal left side are absorbed. The NN rule was left out, so
some inputs stay "unknown" (it was added in v0.12). See [design.md](../../design.md), v0.5.

## Alternatives

| Alternative | Why not |
|---|---|
| Separate ABox data structure and algorithms | Not recorded; inclusions with nominals reuse the TBox machinery and its proofs |
| Internalize assertions like other general inclusions (first draft) | Each assertion became a disjunction on every node; memory blew up |
| Only hand-rewrite the example TBox | Needed as well at the time, but it does not fix assertions; v0.6 automated it |
| Ship the example theorems without kernel proofs, or prove them on the large server | Set aside while the cause was found; after absorption they check in 3.5 s |

## Consequences

- OWL has no unique name assumption: one first example was answered "no" correctly, because two
  parent names could denote one individual. Both versions are kept as theorems.
- Memory caps: `ulimit -v` stops Lean from starting threads; use a `systemd-run` scope with
  `MemoryMax`.

## Sources

[design.md](../../design.md) v0.5 (measurements table); CHANGELOG 0.5.0; development logs of 2026-12-18. Written after the fact on 2026-12-25.
