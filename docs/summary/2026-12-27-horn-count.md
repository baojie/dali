# Summary: non-Horn axioms of the ORE 2015 timeouts (roadmap L7, first step)

Date: 2026-12-27. Data: the 209 timeouts and 5 unsupported ontologies of the full EL and DL
classification tracks with v0.52.0 (180 s). Script: `scripts/ore-horn.py`.

## Method

Every concept inclusion C ⊑ D is Horn when C is built from ⊤, ⊥, names, nominals, ⊓, ⊔, ∃ and ≥,
and D from those and ∀, ≤1 with a Horn filler, ¬ of a Horn left side, and disjunctions in which at
most one disjunct is not such a negation. Anything else (a real disjunction on the right, ≤n with
n ≥ 2, ¬, ∀ or ≤ on the left) is non-Horn.

## Result

| track | timeouts | all Horn | 1–10 non-Horn | 11–100 | more |
|---|---:|---:|---:|---:|---:|
| EL | 52 | 52 | 0 | 0 | 0 |
| DL | 157 | 59 | 14 | 64 | 20 |

By size, EL: 1 up to 10,000 axioms, 12 up to 100,000, 39 above, all Horn. DL: 3 of 20 up to 10,000 are
Horn, 19 of 67 up to 100,000, 37 of 70 above. Five DL ontologies did not load in the script. The
non-Horn axioms are mostly real disjunctions on the right (98 ontologies), then ≤n with n ≥ 2 (22) and
negation on the left (8).

## One EL timeout up close: ore_ont_6198

11,300 inclusions (names, ⊓, ∃) and two transitive roles, 6,595 names, inside Dali's EL fragment.
With v0.56.0 and traces in the classifier:

- The EL saturation, the model and its check (`checkLocal`) take 1.4 s: 14,177 nodes, no
  unsatisfiable name, 144,722 subsumer entries.
- Phase 1 is all hits on that model (one test, for ⊥).
- Phase 2 takes about 2,000 told subsumptions from the axioms, then runs tableau tests for the
  rest: four in 200 s, and the fourth (A ⊓ ¬B for one pair) does not end. The refutation of one
  EL subsumption by the tableau grows a large graph; the saturation has already derived it.

Two other observations: ore_ont_1555 (an EL-track ontology with nominals, data values and
disjointness) is outside Dali's EL fragment and spends its time in subset blocking before phase 1;
and the reader already gives every IRI a short name, so the short-name experiments measured nothing.

## What it means

111 of the 209 timeouts need no branching at all. Dali already saturates EL knowledge bases, but only
to get one model that refutes the non-subsumptions; every subsumption that holds is still proved by
its own tableau test, and these are what run out of time on large ontologies. A checked certificate
for the saturation would prove all of them at once: `docs/note/implemented/2026-12-27-el-certificates.md`.
With the certificates in v0.57.0, 7 of the 52 EL timeouts classify at 180 s (the largest 113,623 axioms
in 50 s), none wrong; ore_ont_6198 takes 6 s instead of a timeout. Most of the other 45 use nominals or
disjointness, so the canonical model of `Dali/EL.lean` does not apply and the time goes into the
pre-model search before phase 1: the next step is that model for OWL 2 EL. For the DL ontologies with few non-Horn axioms, the same certificate covers the names that do not
reach them (hybrid classification), and the tableau tests remain for the rest.
