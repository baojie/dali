---
created: 2026-12-27 18:00 -0800
author: baojie
issue: -
context: roadmap 3.6 (L1), the DL ontologies up to 10,000 axioms that still time out
---

# Note: learned conflicts looked up in the label sets, and the ∀/∃ clash test per node

Status: implemented

Version: v0.56.0

## Problem

On ore_ont_9540, 35 % of the run was `CG.has`, nearly all of it from `Learned.hit`: before every
step the search looks up the conflicts it has learned, and confirms each candidate by scanning the
fact list for each of its facts. The hot path was the run behind the proved unsatisfiability answer
(`runLearn`), not only the pre-model searches. Another 21 % was the test that ∀r.C and ∃r.D exclude
each other: for each ∀ in a label it scanned the whole label for an ∃ and built nnf(¬D) for each.

## Decision

- `searchLearn` takes the step first, which brings the search state up to the graph, and then looks
  up the learned conflicts; with memory on, the facts of a conflict are confirmed in the label hash
  sets of the state (`FState.pre`), the edges and inequalities in the lists as before. This is search
  code: a conflict found becomes a refutation that `Refutation.check` checks at the end
  (`runLearn`), or, in the pre-model and later searches, a search that gives up. Without memory, as in
  kernel proofs, nothing changes.
- The ∀/∃ test takes the ∃ of a label with their negations once per node, in label order, and gives
  the same answer as before.

## Consequences

- `CG.has` falls from 35 % to 4 % of the ore_ont_9540 profile; ore_ont_9540 runs in about 250 s
  (timeout at 300 s before).
- ORE 2015 up to 10,000 axioms, 300 s, beside v0.55.0: DL 150 to 151 (ore_ont_9540), every other
  result the same; 0.6 % less time over DL and 1.8 % over EL.

## Tried with it

Subset blocking through the label hash sets (`blocks` with a membership function): concept equality
on ore_ont_7216 falls from 32 % to 9 % of the profile, but hashing concepts rises by about as much,
and no ontology that finishes is faster. Not taken; the patch is kept for a later run.
