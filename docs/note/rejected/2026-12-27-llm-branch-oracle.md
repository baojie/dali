---
created: 2026-12-27 00:00 -0800
author: baojie
issue: -
context: ideas for large ontologies
---

# Note: a language model as oracle for search decisions

Status: rejected: no measured headroom in branch order on the current timeouts

## Problem

Some tests time out. A search decision is a place where an unverified adviser could help without
touching soundness.

## Plan

Have a language model choose disjunctions or their sides. First measure with random orders whether
other choices help at all.

## Alternatives

| Alternative | Why not |
|---|---|
| Call the model at every decision | Thousands of decisions per test, each call far slower than a search step. |
| Call the model once per hard test | Random orders showed no large speedup to aim for. |
| Model proposes lemmas, proved before use | Not tried. |
| Model designs heuristics offline, kept by benchmark | Not tried. |

## Consequences

Measurements: `../../summary/2026-12-27-branch-order.md`. Worth another look if most timeouts become
single hard tests with disjunctions.

## Sources

The summary above.
