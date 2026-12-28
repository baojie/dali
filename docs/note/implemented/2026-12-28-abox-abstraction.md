---
created: 2026-12-28 09:00 -0800
author: baojie
issue: -
context: roadmap 3.6, DL ontologies with large ABoxes
---

# Note: ABox abstraction and the split with data ranges

Status: implemented

Version: v0.59.0

## Problem

40 of the 119 large DL timeouts stop in the consistency check or the pre-model search: a tableau on
up to 750,000 individuals. Counted by asserted concepts and kinds of role and data assertions, most of
these ABoxes have few types: 4 to about 2,000.

## Decision

`Dali/Abstract.lean` (unproved) keeps one individual per type, asks `isSatI` for a model of this small
knowledge base, and unfolds it: every individual gets a node with the labels of its representative,
copies of its edges to anonymous successors, and its own role and data assertions. `Graph.checkLocal`
decides whether this is a model. Tried from 1,000 individuals on, when the types are at most a quarter
of them. The model of the types also seeds the satisfiability phase.

A large ABox with data ranges in the TBox could not be set aside (`splitOKB`). Most such TBoxes only
separate objects from data (A ⊑ ¬data, ⊤ ⊑ ∀p.data). `KB.not_sub_of_valueless` (`Dali/Split.lean`,
proved) shows that a model of the TBox **without data values** can be joined with a model of K, so
with `splitDataB` the classifier takes only such models; if a test stays undecided, it falls back to
the old path.

## Alternatives

| Alternative | Why not |
|---|---|
| A separate greedy model builder with its own rules | the existing search already handles inverses, counting and nominals; on the types it is small |
| Summaries that derive entailments (SHER, abstraction refinement) | only a model is needed; the checker vouches for it, so no new proof |
| Fold all individuals of a type into one node | an individual's data values and role targets differ; one node cannot carry them under functional roles |

## Consequences

The abstraction was tried on 33 of the 119 and accepted by the checker on 10 (750,000 individuals with
4 types: built and checked in 3 s). Only one ontology classifies because of it (ore_ont_1685, equal to
HermiT once the URI data assertions HermiT cannot read are removed). The others then stop in the
search on the types, in the check of the unfolded model, or in the satisfiability phase. No
refinement: a model the checker refuses is dropped.

## Sources

Glimm, Kazakov, Liebig, Tran, Vialard, ISWC 2014 (abstraction refinement); Dolby et al., SHER
(summary ABox). `docs/summary/2026-12-28-dl-large-first-cycle.md`.
