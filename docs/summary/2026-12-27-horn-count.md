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

## What it means

111 of the 209 timeouts need no branching at all. Dali already saturates EL knowledge bases, but only
to get one model that refutes the non-subsumptions; every subsumption that holds is still proved by
its own tableau test, and these are what run out of time on large ontologies. A checked certificate
for the saturation would prove all of them at once: `docs/note/proposed/2026-12-27-el-certificates.md`.
For the DL ontologies with few non-Horn axioms, the same certificate covers the names that do not
reach them (hybrid classification), and the tableau tests remain for the rest.
