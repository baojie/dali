---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: first ORE 2015 baseline: ABox-heavy ontologies timed out
---

# Note: Set the ABox aside in classification, by theorem

Status: implemented

Version: v0.28.0 (3be774c)

## Problem

With hundreds of assertions, every satisfiability and subsumption test expanded the whole ABox again. Ontologies with under 100 classes took over 100 s or timed out.

## Decision

`classify` checks consistency once and then classifies the names against `K.tboxPart`, when the TBox and definitions have no nominal and no data range.
`Dali/Split.lean` proves that the TBox's counter-models then refute in K, by the disjoint union of a model of K and a model of the TBox (`KB.not_sub_of_split`, `KB.sat_of_split`, `KB.sub_of_gcis`). `KB.splitOKB` decides the condition.

## Alternatives

| Alternative | Why not |
|---|---|
| Join the TBox's models to the model of K at run time and let `Graph.check` accept it | tried and dropped, see [the rejected note](../rejected/2026-12-24-runtime-union-of-models.md) |
| Keep only the assertions the TBox's nominals can reach | not built: the nominals tie the two parts together, so it has the same problem as the runtime union |
| Start each test from the checked ABox model | not done; [proposed](../proposed/2026-12-24-pre-model-reuse.md) |

## Consequences

- ore_ont_11316: 48 s to 15 s; ore_ont_11577: timeout to 1.2 s.
- Not covered: TBoxes with nominals (for example hasValue in class axioms, ore_ont_13762) or data ranges. Data ranges would need a proof that merges equal values.

## Sources

`docs/design.md` (v0.28.0), CHANGELOG 0.28.0, commit 3be774c, agent session logs. Written after the fact on 2026-12-25.
