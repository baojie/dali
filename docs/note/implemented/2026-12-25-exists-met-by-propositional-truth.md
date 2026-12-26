---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: why ore_ont_541 did not classify
---

# Note: ∃ is met by a neighbor where the filler is true by its label

Status: implemented

Version: v0.35.0 (61c18b9)

## Problem

For ∃r.(A ⊔ B) next to a neighbor labeled A, the rule built a new successor. With inverse roles the existential often points back to the parent, and the graph grew until blocking: 1,933 nodes on a 39-axiom core.

## Decision

The ∃ rule accepts an r-neighbor where C is true by the propositional rules (`trueIn`), and any neighbor for ∃r.⊤. Search code only: a satisfiable answer is still a checked model.
The core was found by ablating the role axioms (inclusions together with inverses were the slow combination) and then delta debugging.

## Alternatives

| Alternative | Why not |
|---|---|
| Blocking changes for the same ontology | tried, not released: [rejected note](../rejected/2026-12-25-equality-blocking-first.md) |

## Consequences

- Core: 6.6 s to 0.12 s, 12 nodes. biotoplite#Action: timeout to 0.13 s. DL'98 bike3 38.8 to 37.6 billion instructions.
- The whole classification of ore_ont_541 still times out: other names build large pairwise-blocked graphs.

## Sources

`docs/design.md` (v0.35.0), `docs/2026-12-24-roadmap.md` item 1.5 cause 3, commit 61c18b9, agent session logs. Written after the fact on 2026-12-25.
