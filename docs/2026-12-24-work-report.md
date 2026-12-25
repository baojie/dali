# Dali Reasoner: work report, 2026-12-24

Status at v0.26.0 (tag `v0.26.0`), eleven days after the first prototype (2026-12-13).
Public repository: https://github.com/baojie/dali.

## 1. What Dali is

Dali is a description logic reasoner for OWL 2 DL (SROIQ(D) with keys) written in Lean 4, without
Mathlib. Every answer carries a certificate that Lean checks:

- "unsatisfiable", "entailed", "inconsistent": a refutation, replayed by a proved checker (`exec`,
  `run_sound`); small examples are also proved in the kernel with `decide +kernel`;
- "satisfiable", "not entailed", "consistent": a finite model, verified by a proved model checker
  (`Graph.check_sound`).

The search itself (rule finders, heuristics, caches, learning) is not proved and does not need to
be: soundness lives in the checker. `#print axioms` on the main theorems shows only `propext`,
`Classical.choice` and `Quot.sound`; there is no `sorry` and no `native_decide`.

Unverified parts: the Python readers that translate ontologies into the reasoner's input (RDF/XML,
Turtle, N-Triples, OWL/XML, Manchester and functional syntax, XSD regular expressions), and the
glue that runs the test suites. Proofs cover the KB as translated.

## 2. How it got here

| Versions | Dates | Content |
|---|---|---|
| 0.1 to 0.5 | 12-13 to 12-18 | ALC to SHOIQ: tableau, general TBoxes with absorption, inverse roles, number restrictions, nominals and ABoxes, with blocking |
| 0.6 to 0.12 | 12-18 to 12-21 | absorption of complex left sides, KRSS/DIG/RDF-XML readers, certified classification, backjumping with checked refutation trees, indexed model checking, the NN rule |
| 0.13 to 0.17 | 12-21 | role chains (SROIQ), Self and role axioms, data values (SROIQ(D)), keys, dates and times |
| 0.18 to 0.24 | 12-21 to 12-22 | optimizations: disjunction order, rule-finder memory, definitions among inclusions, indexed checker, incremental graph view, conflict-directed splitting, checked conflict learning, anywhere blocking |
| 0.25 | 12-24 | all OWL 2 syntaxes |
| 0.26 | 12-24 | the rest of the OWL 2 datatype map; counting data values with proofs |

Details per version are in `CHANGELOG.md`; the reasoning behind each design is in `docs/design.md`.

## 3. Results at v0.26.0

No suite has a wrong answer.

| Suite | Result |
|---|---|
| W3C OWL 2 tests, Approved (350 tasks) | 350 pass, in RDF/XML and in the OWL API's Turtle, OWL/XML, Manchester and functional syntax |
| W3C OWL 2 tests, Extracredit (31) | 21 pass, 7 unknown, 3 timeout (15 s) |
| W3C OWL 2 tests, Proposed (9) and no status (21) | all pass |
| WebOnt OWL 1 reasoning tests (281) | 181 pass, 7 unknown, 92 unsupported (82 of them OWL Full), 1 erratum |
| Liebig (31), KRSS (5) | all pass |
| DIG (49) | 45 pass, 3 unknown, 1 unsupported |
| DL'98 hierarchies (31) | 29 exact, 2 differ only by documented errors in the expected trees |
| Modularity (9) | 6 pass, 3 unsupported |
| W3C RDF Turtle tests (313) | all pass |

Erratum means the expected answer is wrong and the reasoner proves it with a checked model; see
`tests/known-errata.md`. Random tests compare the reasoner against itself under different search
options and encodings (for example blocking variants, definitions against inclusions, data values
against individuals); their counts are regression baselines.

## 4. Open work

The ordered plan is in [the roadmap](2026-12-24-roadmap.md):

1. Large cardinalities (WebOnt 903 to 910): numbers such as 600 or 60,000 encoded with functional
   roles. WebOnt 909 turned out to be a test error (a one-element model satisfies it). The others
   need proved counting rules and model builders that do not create one node per number.
2. Speed: three Extracredit consistency checks (WebOnt 662 to 664) do not finish; wine is close
   to the 15 s limit.
3. Optimizations from other open-source reasoners (HermiT, FaCT++, Konclude, ELK, Pellet), studied
   for ideas and ported under the same rule: whatever they add is checked.
4. An assessment of GPU acceleration: which parts are data-parallel enough, with an untrusted GPU
   oracle whose results Lean checks.
5. owl:topDataProperty, the one OWL 2 DL feature not supported (no W3C test uses it).

## 5. Reproducing

`README.md` lists the build, the test programs and the scripts that fetch the suites (they are not
vendored). Kernel proofs that run the reasoner need several GB of memory; the suite scripts cap
memory at 12 GiB.
