---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: a new disagreement on DL'98 fss-gcis
---

# Note: Count a disagreement as a data error only with a checked proof, and keep it visible

Status: implemented

Version: recorded from v0.7.0 (babfe10); mechanized in v0.11.0 (c960d10)

## Problem

An expected answer can be wrong. Silently accepting the reasoner's answer would hide reasoner bugs.

## Decision

Errors go to [`tests/known-errata.md`](../../../tests/known-errata.md) with a derivation. For DL'98,
`dalibench` prints a separate `ERRATUM` line only after both inclusions of each equivalence are
proved and every row matches after expanding exactly those aliases. The raw comparison stays.

## Alternatives

| Alternative | Why not |
|---|---|
| Edit the fetched expected tree | Data is not vendored or rewritten |
| Count the ontology as an exact pass | It is not; exact and erratum results are reported apart |

## Consequences

- ckb-gcis: 75/81 raw, 81/81 expanded. fss-gcis: 120/134 raw, 134/134 expanded.

## Sources

`tests/known-errata.md`; design.md "Stage 4". Written after the fact on 2026-12-25.
