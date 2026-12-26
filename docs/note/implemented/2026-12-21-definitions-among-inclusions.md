---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: SWEET modularity and WebOnt 201 timing out
---

# Note: recognize definitions written as two inclusions, and build tables once per KB

Status: implemented

Version: 0.20.0, 2f911a5

## Problem

A ≡ C reached the reasoner as two inclusions, and the second became a choice at every node
(`WebOnt-description-logic-201`: 75 nodes, 1,500 open choices). SWEET, with 1,619 goals, absorbed
the same TBox once per goal.

## Decision

`KB.define` chooses pairs to treat as lazily unfolded definitions; the choice is unproved but the
condition that matters is rechecked, and `KB.define_models` proves the models are the same.
`KB.prep` computes the absorbed TBox and its soundness proof once per KB, with triggers in hash
buckets. See [design.md](../../design.md), "Definitions among the inclusions".

## Alternatives

| Alternative | Why not |
|---|---|
| Always use the rewritten KB | A few random cases changed from an answer to unknown, so the front end asks the original KB after an unknown. |

## Consequences

DL'98 31 of 31 (`embassi-3` in about 6 s), Approved 347 (from 341), Extracredit 13 (from 8), WebOnt
161, SWEET 46 s to 7 s. `dalidefinetest` requires both forms to agree. Some random examples explode
in both forms, because fuel limits depth, not total steps.

## Sources

Commit 2f911a5, CHANGELOG 0.20.0, design.md, and the agent session record. Written after the fact on 2026-12-25.
