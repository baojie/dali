---
created: 2026-12-26 12:00 -0800
author: baojie
issue: -
context: large ontologies; roadmap 3.6, the EL part
---

# Note: one saturation model for an EL knowledge base

Status: implemented

Version: v0.49.0

## Problem

Classification searched a model for every class name and checked each against the knowledge base.
On EL ontologies of a few thousand axioms this was hundreds of models, and above ten thousand names
no answer within 300 s.

## Decision

- `Dali/EL.lean` (unproved) saturates an EL knowledge base (⊤, ⊥, names, ⊓, ∃, role inclusions,
  chains, transitive roles) and builds its canonical model, one node per satisfiable name.
- `classifyCore` gives this graph to the checker before the satisfiability tests. If it passes, it
  refutes every non-subsumption at once; only the subsumptions that hold are still tested.
- A model this large needs a checker that does not scan all nodes. `Dali/Local.lean` checks an
  inclusion only at the nodes that can be in its left side (`checkLocal_sound`, proved), and
  `Dali/Graph.lean` builds the adjacency rows in one pass, hashes long rows and follows role chains
  through successor tables, each with a proved equivalence.

Soundness stays in the checker: a mistake in the saturation costs a rejected model, never a wrong
answer. The axioms of the theorems are `propext`, `Classical.choice`, `Quot.sound`.

## Alternatives

| Alternative | Why not |
|---|---|
| Saturation with a derivation per subsumption, checked by a proved rule checker | Removes the remaining tests too, but needs soundness proofs of every rule. Still planned (roadmap 3.6); the seed model is the first, smaller step. |
| Saturation on a GPU | At most 4 times faster than the best CPU code, on a step that takes seconds (`../../summary/2026-12-26-el-saturation-gpu.md`). |
| The model alone, with the old checker | Checking a large graph cost more than the tests saved: one ontology went from 5 s to 30 s. |

## Consequences

- Measurements: `../../summary/2026-12-26-el-saturation.md`.
- Only for knowledge bases entirely in the fragment; no inverse or disjoint roles.
- Each subsumption that holds and is not told still costs a tableau test.
- The classifier keeps an n × n table of candidates; on an ontology with 34,600 classes this needs
  23 GB.

## Sources

Commit of this note; `docs/2026-12-26-large-ontology-strategy.md`.
