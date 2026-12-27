---
created: 2026-12-27 12:40 -0800
author: baojie
issue: -
context: roadmap 3.6 (L1), DL ontologies between 10,000 and 100,000 axioms
---

# Note: the indexes of the merge rules kept in the search state

Status: implemented

Version: v0.54.0

## Problem

v0.51.0 and v0.52.0 replaced the quadratic scans of the nominal and value merge rules by maps built in
one pass over the labels at every step. On three DL ontologies over 10,000 axioms that time out
(ore_ont_9429, 2792, 443), a profile with v0.53.0 put about 40 % of the run in that pass for data
values and in its keys: `reprStr` of every value, through `Format.pretty`, at every step.

## Decision

`FState.nomAt` and `FState.valAt` map each nominal, and each data value by a hash of its fields
(`Value.hashKey`), to the nodes whose labels hold it. `refresh` adds the new facts at each step and
rebuilds both with the view after a merge; the lists may hold nodes that are gone, which the rules
filter. The rules look only at entries with two live nodes and pick the same pair as the list version:
the first awake node i among them, the first nominal or value of its label shared with another node,
and the first such node j; for values the value itself is still compared. Without memoization (kernel
proofs) the rules are the list versions.

Search code only; nothing new to prove.

## Alternatives

| Option | Why not |
|---|---|
| Keep the per-step maps with a cheaper key | Still one pass over all labels per step |
| A 64-bit label signature in front of subset blocking (`blocks`) | Measured with this change: ore_ont_960 145.8 s against 126.9 s for v0.53.0 (this change alone: 103 s) |

## Consequences

- ore_ont_960 beside v0.53.0: 123.6 s and 122.6 s to 102.6 s and 104.8 s, byte-equal output;
  ore_ont_5502 unchanged. The three ontologies above still time out at 300 s.
