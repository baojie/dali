---
created: 2026-12-26 01:00 -0800
author: baojie
issue: -
context: ore_ont_1481 still took 139 s after v0.41.0; most of its tests are subsumptions that hold
---

# Note: unsatisfiability from the TBox alone, and label sets in the checker

Status: implemented

Version: v0.42.0

## Problem

When the TBox has nominals the ABox cannot be set aside (v0.28.0), so every test of classification
runs with all assertions. v0.38.0 starts a test from the model of the ABox, but only a model can come
out of that: a clash there proves nothing, and the test is rerun from scratch with the whole ABox.
In ore_ont_1481 (1,063 individuals) 802 of 951 tests are subsumptions that hold, so most tests paid
for the full search twice.

A profile of the rest showed `List.elem` on strings at 16–19 % of the time, mostly in the checker:
the table of an atom asks, for every node, whether its label list contains the name.

## Decision

1. **The TBox alone first.** Every model of K is a model of K with fewer axioms, so a concept that is
   unsatisfiable with the class axioms only (`K.tboxPart`) is unsatisfiable in K
   (`KB.unsat_of_gcis` in `Dali/Split.lean`, three lines). `classifyCore` now tries each test on the
   TBox first, when the pre-model is used (the TBox has nominals); an unsatisfiable answer is taken
   with that proof. A model of the TBox alone proves nothing in K and is dropped; the test then goes
   to the pre-model and last to a search from scratch, as before.
2. **Label sets in the checker.** `extensionB` becomes `extensionW`, parametric in a table of
   per-node sets and a membership test. The kernel version keeps the label lists; the compiled
   version builds a `Std.HashSet` per node once per check (`labSets`). `indexedCheckW_eq` proves the
   indexed check equal to `referenceCheck` for any membership test that agrees with
   `List.contains`, and `@[csimp] indexedCheck_eq_fast` swaps in the hash sets (the pattern of
   v0.32.1 and v0.38.0). Kernel `decide` never sees the hash sets.

Soundness does not move: the TBox step returns only unsatisfiability proofs, and the checker's
answer is unchanged by the csimp lemma.

## Alternatives

| Option | Why not |
|---|---|
| TBox step after the pre-model | Positive tests would still run the pre-model search first; in 1481 that is 802 wasted searches |
| TBox step without nominals too | Without TBox nominals the ABox is already set aside (v0.28.0); the step would repeat the same test |
| Take models of the TBox alone as well | Not sound: the ABox can make the concept unsatisfiable through nominals |
| csimp on `extensionB` alone | It is called once per class axiom, so it would rebuild the sets for every axiom |
| An inverted index atom → nodes | Needs a proof about `Std.HashMap` contents; the sets give most of the gain with a one-line proof |
| Pass the membership test as a closure without the table | Risk that compiled code rebuilds the sets per call after eta-expansion |

## Consequences

- ore_ont_1481: 139 s to 65–75 s (802 tests from the TBox, 149 from the pre-model, none from
  scratch); ore_ont_13035 159 s to 127 s; ore_ont_2453 24.8 s to 17–20 s.
- The TBox is prepared a second time (`KT.prep`) when the pre-model is used.
- A test that is satisfiable now pays for one more search, on the smaller TBox; on 2453 and 13035
  the net is still a gain.
- The stats line of `owlbench` reports the count `from the TBox`.

## Sources

- Monotonicity of DL entailment; the same argument as `KB.sub_of_gcis` (v0.28.0).
- Konclude's pre-model reuse (Steigmiller, Liebig, Glimm) motivates the order: models from
  the ABox model, proofs from the TBox.
