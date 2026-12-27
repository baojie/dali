---
created: 2026-12-27 08:40 -0800
author: baojie
issue: -
context: roadmap 3.6 (L1), the group satisfiability tests of the SWEET modules (ore_ont_960)
---

# Note: the nodes of each data value in one pass, for the value merge rule

Status: implemented

Version: v0.52.0

## Problem

After v0.51.0 (`note/implemented/2026-12-27-nominal-merge-index.md`) a profile of the group
satisfiability tests of ore_ont_960 put a third of their time in one list search. It is the rule that
merges two nodes standing for the same data value: whenever the graph has data, at every step, for every
live node i and every data value in its label, it went through all nodes j > i asking whether the
value is in the label of j. The group graphs start from the pre-model (about 1,400 nodes), so this was
nodes² per step. The first guess, the lookup of a nominal's node for ∃r.{o}, was wrong: indexing it
changed nothing (`note/rejected/2026-12-27-finder-memoization.md`).

## Decision

With memoization on, one pass over the labels of the awake live nodes builds a map from the printed form
of each value (`reprStr`) to its nodes in increasing order. The rule takes the first j > i in that list
that passes the old test, which still compares the value itself; the list holds every candidate the old
scan would accept and in the same order, so it is the same pair and the search makes the same steps.
Without memoization (proofs in the kernel) the rule is the old list version.

Search code only; nothing new to prove.

## Alternatives

| Option | Why not |
|---|---|
| A `Hashable Value` instance | `Value` holds rationals and zones; the printed form is enough as a key because the old test still decides |
| Keep the map in `FState` across steps | A pass per step is already small next to the rest of the step |

## Consequences

- ore_ont_960, side by side with v0.51.0 on the same server: whole run 160 s to 119 s, byte-equal output.

## Sources

- perf with frame-pointer call graphs on the group tests of ore_ont_960, and the C code of the hot
  specialization (`findAwake_spec__41_spec__62`, which builds `Act.valMerge`).
