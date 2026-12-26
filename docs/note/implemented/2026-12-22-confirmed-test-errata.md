---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Tests whose expected answer is wrong (first Manifest010, then 909)
---

# Note: count a wrong expectation as an erratum only after a second checked model

Status: implemented

Version: 0.24.0 (d3cc516) and 0.27.0 (15df9c6)

## Problem

WebOnt `miscellaneous/Manifest010` expects an entailment that does not hold, and
`description-logic/Manifest909` expects an inconsistency although a one-element model exists.
Counting them as failures is wrong; counting them as passes would hide a disagreement.

## Decision

The runners (`scripts/stage3.py`, and `stage5.py` for 909) add one axiom that pins down the
counter-model (no `hasDrink` successor; no f-K-to-1 successor), require a checked model, and report
`erratum`, never `pass`. Arguments: [known-errata.md](../../../tests/known-errata.md).

## Alternatives

| Alternative | Why not |
|---|---|
| Report them as pass | The expected answer is what the suite defines; the difference must stay visible. |
| Accept the first counter-model | For 010 it goes through our encoding of the conclusions; the second model confirms without that encoding. |

## Consequences

The confirmation runs every time, so a later regression would remove the erratum. The countermodel
for 010 needs about 115 s against a 120 s limit and counted as a timeout at 0.27.0; reverting the
changes of that version and comparing with 0.26.0 showed it was not a regression.

## Sources

Commits d3cc516 and 15df9c6, CHANGELOG 0.24.0 and 0.27.0, tests/known-errata.md, agent session record. Written after the fact on 2026-12-25.
