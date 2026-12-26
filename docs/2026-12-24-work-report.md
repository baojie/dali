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

## 6. Update, 2026-12-26: speed of each version (v0.45.0)

Open item 2 (speed) and item 4 (GPU) have moved since v0.26.0. The classifier was profiled on ORE 2015
and optimized in 16 releases, and each release was measured under one standard: the same machine, the same
toolchain, the same 14 ontologies (8 EL, 6 DL), user CPU seconds, answers compared by checksum.

![user CPU per version](img/2026-12-26-version-speedup.svg)

| Version | 0.17 | 0.20 | 0.24 | 0.27 | 0.28 | 0.29 | 0.30 | 0.32.1 | 0.34 | 0.37 | 0.38 | 0.39 | 0.42 | 0.43 | 0.45 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Sum over 14 tasks (s) | 1908+ | 1274+ | 1040+ | 1045+ | 668 | 372 | 239 | 195 | 145 | 130 | 92 | 90 | 93 | 86 | 70 |

- At least 27 times faster from v0.17.0 to v0.45.0 (at least 18 from v0.20.0) and 9.5 times from v0.28.0.
  Up to v0.27.0 four to twelve of the 14 tasks time out at 150 s (counted as 150 s, so those sums are lower bounds); from v0.28.0
  none does. Every finished run gives the same answer in every version.
- Where the gain came from: the ABox set aside with a proof (0.28), classification traversal (0.29), integer ids for names and `refine` reading the
  labels (0.30, 0.31), a faster model checker (0.32 to 0.34, 0.36), the search's own tables and
  duplicate removal (0.37, 0.39), pre-model reuse (0.38), sparse candidate rows (0.43), axioms indexed by the name they need (0.45). Every step is
  either inside the proved checker with a proof, or in the search where the checker still vouches for
  each answer.
- Not kept, with the measurements: candidate rows as byte arrays, batch-parallel satisfiability tests
  (4 to 10 times the CPU for a small wall-clock change), a hash set in the tableau clash test, and
  three other candidates. See [the profile notes](2026-12-25-profile-ore.md).
- GPU (item 4): the profile has no cost left that is data-parallel in a way a GPU pays for, and the
  literature has no GPU reasoner for EL or DL tableau. The one plausible use is an untrusted GPU
  oracle for EL saturation, whose answers Lean would check. See
  [the survey](2026-12-25-gpu-literature.md).
- 0.42 is about 4% slower than 0.39 on this set (noise on the long tasks is of that size).
- Versions before 0.17 are not measured: they lack the datatypes of the task format, so the benchmark
  program does not compile against them.
- Method and per-task table: [speed by version](2026-12-26-version-speedup.md).

## 7. Update, 2026-12-26: v0.46.0, v0.47.0 and the course

- v0.46.0 finds definitions with hash indexes (3.04 s to 0.01 s on one EL ontology).
- v0.47.0 checks transitive and inverse roles over the neighbors of a node: ore_ont_960 goes from 4,150 s
  to 1,214 s. ORE 2015 up to 10,000 axioms on a 128-core server: EL 158, DL 130 (v0.44.0 on the same
  machine: 158 and 129), no different answer.
- Parallel satisfiability tests with a persistent knowledge base, and EL saturation on GPU and CPU, were
  measured as experiments; neither is released. See `summary/2026-12-26-parallel-scaling.md` and
  `summary/2026-12-26-el-saturation-gpu.md`.
- A public course, "Optimization Techniques for Ontology Reasoners", is at https://dali.baojie.dev, with
  notes and slides in English and Chinese and a book edition of the notes (sources in `course/`).
