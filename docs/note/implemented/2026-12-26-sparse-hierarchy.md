---
created: 2026-12-26 20:00 -0800
author: baojie
issue: -
context: large ontologies; roadmap 3.6, memory of the classifier
---

# Note: sparse rows for the class hierarchy and the candidates

Status: implemented

Version: v0.50.0

## Problem

The classifier held the hierarchy as n × n booleans, one pointer-sized slot each, and each candidate
row as a byte per name. With 34,600 classes that is about 10 GB for the hierarchy alone, and an EL
ontology of that size needed more than 12 GB although its hierarchy has 124,000 pairs. Stage 2 and
the output also visited all n² pairs.

## Decision

- `Hier.sup` holds for each satisfiable name the set of its proved superclasses; an unsatisfiable
  name has none and is below everything. Read it through `Hier.has` and `Hier.supers`.
- A candidate row that is partly refined is the ascending list of the names still possible;
  membership is a binary search. `refine` uses one byte table for all nodes of a model.
- Stage 2 walks only the candidates of a row, in the order it used before.

Nothing proved changes: the tables hold verdicts, the proofs are made and checked as before.

## Alternatives

| Alternative | Why not |
|---|---|
| Bit matrix | 150 MB at 34,600 names but 1.25 GB at 100,000, mostly zero, and the loops stay quadratic. |
| Keep the byte table of each row beside the list | It is the memory that grows with rows × names. |

## Consequences

- Measurements: `../../summary/2026-12-26-sparse-hierarchy.md`.
- A row that stays `full` (never refuted by a model) is still tested against every name.
- Ontologies with dense hierarchies pay more per entry in a hash set than in a bit.

## Sources

Commit of this note; `2026-12-26-el-saturation-model.md`.
