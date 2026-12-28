---
created: 2026-12-27 20:30 -0800
author: baojie
issue: -
context: roadmap 3.6 (L1, concepts as numbers), the DL ontologies up to 10,000 axioms that still time out
---

# Note: concept ids in the search state

Status: proposed

## Problem

After v0.56.0 the remaining DL timeouts up to 10,000 axioms spend their time comparing and hashing
concepts:

- ore_ont_7216: concept equality 32 %, nearly all of it subset blocking (`blocks`, label of j inside
  the label of w, with list membership); ore_ont_1016: 17 %, the same caller.
- Subset blocking through the label hash sets (tried with v0.56.0) cut equality on ore_ont_7216 to
  9 % but added about 9 % of hashing: every query hashes the concept again, four levels deep.
- A weaker hash is slower (more collisions, `rejected/2026-12-27-cheaper-concept-hash.md`), and short
  names change nothing on ore_ont_9540, ore_ont_960 or ore_ont_5502 (246 s / 248 s, 103 s / 102 s,
  202 s / 202 s): the cost is the walk over concept trees, not the strings at the leaves.

So each distinct concept should be hashed and compared once, and the search should work with a number.

## Proposal

Keep `Concept` and `CG` as they are: the proved code, `exec`, the checker and the kernel proofs do not
change. Give the search (FState, the rule finder, blocking) numbers for concepts:

1. **Closure table at preparation.** Labels hold, nearly always, concepts from the closure of the
   KB: the NNF subconcepts of the absorbed TBox, the told concepts and their negations. `Prep` builds
   `ids : Std.HashMap Concept Nat` and `byId : Array Concept` for this closure once. Concepts not in
   it (built by the search, e.g. by merging values) get the next number when first seen.
2. **Labels as id sets.** `FState.labS : Array (Std.HashSet Concept)` becomes `Array (Std.HashSet Nat)`
   (or a sorted array of ids), kept in `refresh` from the new facts; each new fact is looked up in
   `ids` once, when it is added.
3. **Rules carry ids.** Where a rule asks for a concept from the TBox (`trueIn`, lazy unfolding,
   ∀ propagation, blocking), the id is taken from a table built with the TBox index, so the query is
   a lookup of a number.
4. **Blocking on ids.** `blocks` tests the id set of j against the id set of w; equality blocking
   compares sorted id arrays.

The search stays unproved: if an id table were wrong, a rule would be missed or proposed wrongly, and
`exec` rejects a wrong step, the checker a wrong model. Kernel proofs run without memory and never
reach the tables, as for the hash sets now.

## Cost and risk

- Memory: one table entry per closure concept (thousands to hundreds of thousands).
- The rule finder reads `v.lab` (lists of concepts) in many places. Step 2 and 4 alone are contained
  (refresh and blocking); step 3 touches the finder rule by rule and can be done one rule at a time,
  measured each time as before.

## Measure

Paired with v0.56.0 on ore_ont_7216, 1016, 9540, 960, 5502; then ORE 2015 up to 10,000 axioms beside
it.

## Steps 2 and 4 alone (measured, not taken)

Ids given on first sight in `refresh` (no closure table), id labels beside the concept hash sets, and
blocking on ids. Byte-equal output, slower everywhere, paired with v0.56.0:

| ontology | v0.56.0 | ids for blocking |
|---|---:|---:|
| ore_ont_9540 | 258 s | 291 s |
| ore_ont_5502 | 89 s | 95 s |
| ore_ont_960 | 102 s | 105 s |

On ore_ont_7216 concept equality falls from 32 % to 8 %, but hashing rises to 17 %: every new fact is
now hashed for the id table as well as for the hash sets, and every query of the rule finder still
hashes its concept. The order must be the other way round: steps 1 and 3 first, so that the rules
ask with ids and nothing is hashed during the search; then the concept hash sets can go, and blocking
on ids comes for free.
