---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: profiling slow ORE ontologies without assertions
---

# Note: Model check skips axioms no node can violate, and visits neighbors only

Status: implemented

Version: v0.29.0 (843d17a)

## Problem

Every satisfiability test model-checked the whole ontology (ore_ont_2129: 5,879 classes, 6,266 axioms), and the indexed checker evaluated ∃ and ∀ over all nodes.

## Decision

`Graph.check` skips an inclusion whose left side, or a definition whose two sides, hold at no node (`mayHold`, `holds_of_mayHold`, `referenceCheck_relevant`).
The indexed checker looks only at neighbors (`nbrs`, `extensionB_eq`). `fixDefs` skips the same definitions. All in proved code; `check_sound` is unchanged.

## Alternatives

| Alternative | Why not |
|---|---|
| Change what the checker accepts | not needed: both are proved equal to the former checker |
| Index the axioms by the atom on the left side | would change the interface of `check`; not done (`docs/2026-12-25-profile-ore.md`, remaining hot spots) |

## Consequences

- With the traversal change: ore_ont_2129 130 s to 27 s. ORE up to 10,000 axioms: EL 150 (147), DL 112 (110); ontologies classified by both versions 1,059 s instead of 3,015 s (EL), 2,270 s instead of 3,157 s (DL).
- The label scan in `mayHold` itself became the next hot spot; see [the label set](2026-12-25-label-hash-set-with-csimp.md).

## Sources

`docs/design.md` (v0.29.0), CHANGELOG 0.29.0, commit 843d17a. Written after the fact on 2026-12-25.
