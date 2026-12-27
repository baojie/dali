---
created: 2026-12-27 09:00 -0800
author: baojie
issue: -
context: roadmap 3.6 (L6, incremental checking), the group satisfiability tests of ore_ont_960
---

# Note: checking the models of satisfiability tests only where an axiom can fail

Status: rejected

## Problem

With v0.52.0, about a third of the run of ore_ont_960 (119 s) is the model check of the group and
single satisfiability tests (`Graph.checkIdx` → `indexedCheckW`). It computes, for every subconcept of
every relevant axiom, a table over all nodes (`extensionW`, `Array.ofFn`), on graphs of about 1,400
nodes that start from the same pre-model.

## Decision

Not changed. Two proved variants were measured beside v0.52.0, both slower, with the same output:

| Check used for the models of satisfiability tests | Whole run |
|---|---:|
| v0.52.0: `checkIdx` (extension tables, label hash sets, hub maps) | 118.7 s, 120.2 s |
| `checkLocal` of v0.49.0 on the relevant axioms: every inclusion evaluated per node by `holdsRow` | more than 600 s |
| Mixed: `holdsRow` on the nodes where the left side can hold when there is such a list, extension tables otherwise (`checkMixed`, with `checkMixed_sound`) | 148.3 s |

`holdsRow` evaluates a concept at one node and shares nothing between nodes: a deep right side is
evaluated again below every candidate, number restrictions look at all nodes, and the plain variant
reads labels from lists instead of the hash sets of the indexed check.

## Alternatives

- Evaluate the right side only below the candidates, with the results of subconcepts shared (a memo
  table per concept and node). It needs a proved equivalence with `holds` for a stateful evaluation.
- Check a group graph incrementally: it is the pre-model, which was checked once, shifted, plus a few
  nodes. It needs a proof that the axioms hold at the old nodes after the new facts, which is not
  true in general (new edges reach old nodes).

## Sources

- perf with frame-pointer call graphs on ore_ont_960 with v0.52.0. The patch is kept outside the
  repository.
