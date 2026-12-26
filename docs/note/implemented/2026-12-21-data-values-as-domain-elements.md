---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Stage 5: datatypes, the largest block of unsupported tests
---

# Note: a data value is one element of the domain; ranges are concepts over proved basic ranges

Status: implemented

Version: 0.15.0, bc18674

## Problem

Most OWL 2 tasks still unsupported after 0.14.0 involved data properties or datatypes.

## Decision

`Interp.val` maps elements to values, and different elements have different values (`ValOK`), so
one value behaves like a nominal. Data properties are ordinary roles. `Dali/Data.lean` has the basic
ranges and `refute` with `refute_sound`; the actions `clashData` and `valMerge` are new. Model
values are assigned by unproved code and verified by the model checker. `datatypes.separate` keeps
individuals and values apart by axioms, and restricts goals to objects: a class may hold at a data
value in a model, which would otherwise give a false counterexample.
See [design.md](../../design.md), "Stage 5, part 4".

## Alternatives

| Alternative | Why not |
|---|---|
| No alternative semantics (such as a separate concrete domain) is recorded | Unknown. What the chosen form buys: number restrictions, role inclusions and disjointness need nothing new for data. |

## Consequences

Approved 309 (from 226), WebOnt 155 (from 114), no task lost its answer. All 9,000 random literal
sets were decided; 2,700 random KBs over 0, 1, 2 agreed with the same KBs over three distinct
individuals. Seven more Approved and eleven more Extracredit tasks were read but timed out.
The datatype map was completed in 0.26.0.

## Sources

Commit bc18674, CHANGELOG 0.15.0, design.md. Written after the fact on 2026-12-25.
