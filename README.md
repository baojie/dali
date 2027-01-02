# Dali Reasoner

**A description logic reasoner for OWL, written in Lean 4, whose yes and no answers come with proofs
or checked counter-models.**

[中文说明](README.zh.md) · [Deutsch](README.de.md) · [Tutorial](docs/tutorial.md) · [中文教程](docs/tutorial.zh.md) ·
[Course on reasoner optimization](https://dali.baojie.dev) ([中文](https://dali.baojie.dev/zh/))

> Status: pre-release, v0.76.0. OWL 2 DL (SROIQ(D) with keys) in all five OWL 2 syntaxes.
> Search can return unknown. Migrated from an internal prototype; its history is kept.

## Quick start

You need [elan](https://github.com/leanprover/elan) (it installs the Lean version in `lean-toolchain`)
and Python 3.10 or later. There are no other dependencies.

```
git clone https://github.com/baojie/dali && cd dali
scripts/tour.py               # guided tour in the terminal; asks for English or Chinese
```

The first run builds the reasoner, which takes a few minutes. The tour has ten short lessons, from
"Tom is a cat" through contradictions, open-world reasoning, transitive and inverse roles, counting,
nominals, role chains and data values, to a question the reasoner cannot decide. The same text, with
the answers, is in [docs/tutorial.md](docs/tutorial.md).

## Ask your own questions

Write an ontology in Manchester syntax (the files in [`examples/tour/`](examples/tour) are templates):

```
scripts/dali.py check    FILE                          # is it consistent?
scripts/dali.py classify FILE                          # class hierarchy, unsatisfiable classes
scripts/dali.py sat      FILE "Bird and not Flyer"     # can this class have a member?
scripts/dali.py sub      FILE Penguin Animal           # is every Penguin an Animal?
scripts/dali.py type     FILE Carol "hasAncestor some Noble"   # is Carol one?
```

```
$ scripts/dali.py type examples/tour/01-hello.omn Tom Dog
  NO  counter-model below: it satisfies every axiom, yet the statement fails at x0
  ── model ────────────────────────────────────────
  x0 (Tom)  Cat, Animal
```

`--lang zh` answers in Chinese and `--timeout` sets the limit in seconds (default 60). Questions about
classes need Manchester, functional or OWL/XML syntax; `check` and `classify` also read RDF/XML and
Turtle. Imports are not followed.

## Course

[Optimization Techniques for Ontology Reasoners](https://dali.baojie.dev) ([中文](https://dali.baojie.dev/zh/)):
19 lectures with notes and slides, readable online or as PDF, from a Lean primer and description logic to
the engineering of a reasoner, with Dali as the running example. An appendix lists 62 optimization
techniques from the literature and the Dali version that first has each one. The LaTeX sources are in
`course/` (CC BY 4.0).

## Why "Dali"

Dali stands for **D**escription **A**gent for **L**ogical **I**nference: the "description" is that of
description logics, and the agent is a reasoner that gives an answer only when it can show why. (The [Chinese README](README.zh.md) reads the name another way.)

## What makes it different

Most OWL reasoners ask you to trust the implementation. Dali Reasoner asks you to trust Lean's kernel,
the statement of the theorems and the reader that translates your file:

- **"Unsatisfiable" / "subsumption holds"** comes with a kernel-checked proof. The proof holds in
  *every* interpretation that satisfies the knowledge base.
- **"Satisfiable" / "subsumption does not hold"** comes with a finite counter-model. The kernel
  checks that this model satisfies *every* axiom of the knowledge base.

The reasoner itself may still have bugs, but a wrong answer cannot carry such a certificate. When the
reasoner cannot decide within its budget, it says *unknown*; it does not guess. Termination and
completeness are not proved, so in some cases the answer is *unknown*. Soundness, both of the
proofs and of the counter-models, is guaranteed.

From the command line the reasoner runs as compiled Lean: its types only allow a yes or no that carries
a proof or a model accepted by the checker, and the kernel has checked those types and the checker, not
each run. In a Lean file (`by decide`, below) the kernel checks the individual answer too.

The reasoner uses only Lean core: no Mathlib, no `sorry`, no `native_decide`.
`#print axioms` shows only Lean's three standard axioms.

Reasoning results can be turned into theorems (from `Dali/Ancestry.lean`):

```lean
-- subsumption holds: the reasoner says yes, `sound` turns that into a statement about all models
theorem grandparent_ancestor :
    K.Sub (.ex hasParent (.ex hasParent noble)) (.ex hasAncestor noble) :=
  (isSubK K _ _).sound (by decide)

-- subsumption fails: the reasoner returns a counter-model, `refute` turns that into a negation
theorem not_ancestor_parent : ¬ K.Sub (.ex hasAncestor noble) (.ex hasParent noble) :=
  (isSubK K _ _).refute (by decide)
```

`isSubK` is the SH engine; `isSubI` and `isSatI` are the completion-graph engine for SHOIQ and above.

## Tests and benchmarks

```
lake build          # compile and check every proof (the examples run the reasoner in the kernel)
lake exe dali       # demo over the example ontologies written in Lean, with proofs or counter-models
lake exe dalitest   # randomized tests, differential and model-checked (about 20 s)
lake exe dalijumptest   # backjump and adversarial certificate checks
lake exe dalinntest     # NN rule
lake exe dalichaintest  # role chains
lake exe daliroletest   # Self and role axioms
lake exe dalidatatest   # data values
lake exe dalidefinetest # definitions among inclusions
lake exe dalireadtest   # KRSS and DIG readers
lake build daliowl && PYTHONPATH=scripts python3 -B -m unittest discover -s tests  # no downloads
scripts/fetch-dl98.sh && scripts/dl98.sh               # DL'98 TBox benchmark
scripts/fetch-pellet-data.sh && scripts/stage1.sh      # Pellet krss-tests and dig-test
scripts/stage3.sh                                      # Liebig and WebOnt (same download)
scripts/stage4.sh                                      # modularity and misc (same download)
scripts/fetch-owl2.sh && scripts/stage5.sh             # W3C OWL 2 tests (Direct Semantics, DL)
scripts/syntaxes.sh && python3 scripts/stage5.py --syntax ttl  # the same from Turtle (or owx, omn, ofn)
scripts/fetch-rdf-tests.sh && python3 scripts/rdftests.py      # W3C Turtle and N-Triples tests
scripts/fetch-ore2015.sh && python3 scripts/ore.py reference --track el/classification --reasoner elk \
  && python3 scripts/ore.py run --track el/classification --reference elk   # ORE 2015 (21 GB unpacked)
```

Test data is downloaded by these scripts, not vendored. The suite scripts cap memory at 12 GiB.

## Results

Standard suites (no wrong answer; run at v0.47.0; the OWL 2 tests also pass alike from Turtle, OWL/XML,
Manchester and functional syntax):

| Suite | Result |
|---|---|
| W3C OWL 2, Approved (350 tasks, 15 s) | 350 pass, in RDF/XML and in the OWL API's Turtle, OWL/XML, Manchester and functional syntax |
| W3C OWL 2, Extracredit (31) | 22 pass, 5 unknown, 3 timeout, and one test shown to be wrong |
| W3C OWL 2, Proposed (9) and no status (21) | all pass |
| WebOnt OWL 1 reasoning (281, 120 s) | 182 pass, 5 unknown, 92 unsupported (82 of them OWL Full), 2 wrong tests |
| Liebig (31), Pellet KRSS (5) | all pass |
| Pellet DIG (49) | 45 pass, 3 unknown, 1 unsupported |
| DL'98 hierarchies (31, 300 s) | 29 exact, 2 differ only by documented errors in the expected trees |
| Modularity (9) | 6 pass, 3 unsupported |

"Wrong test" means that the expected answer is wrong and the reasoner shows it with a checked model;
see [the errata](tests/known-errata.md). Proofs cover the KB as translated: the readers are unverified.


Real ontologies, ORE 2015 classification (v0.48.0, ontologies up to 10,000 axioms, 300 s each, 3 in parallel)

| Track | Reference | Same hierarchy | Different | Timeout | Unsupported | Partial |
|---|---|---:|---:|---:|---:|---:|
| EL (165) | ELK | 158 | 0 | 7 | 0 | 0 |
| DL (165) | HermiT | 138 | 0 | 22 | 4 | 1 |

"Same hierarchy" means the same subsumptions (all pairs, not only direct ones) and unsatisfiable
classes as the reference, with every subsumption proved and every non-subsumption refuted by a
checked or proved model (each decision is certified; no theorem covers assembling them into the
hierarchy). v0.27.0 had 144 and 101. v0.28.0 set the ABox aside, with a proof that it
may be (`Dali/Split.lean`): 147 and 110. v0.29.0 needs fewer tests and checks only the axioms a
model can violate: 150 and 112, and the ontologies both versions classify take 1,059 s instead of
3,015 s (EL) and 2,270 s instead of 3,157 s (DL). The median time of a classified ontology is 1.4 s; the
timeouts are TBoxes with nominals, hard single tests in SRIF and SHOIN(D) ontologies, and large
TBoxes with many tests. The v0.48.0 run reported four unsupported inputs involving
rdfs:Literal (2), owl:topDataProperty (1) and SWRL (1).
v0.35.0 classifies 4 more DL ontologies (116). v0.38.0 (with v0.36.0) classifies 153 and 127: tests
start from the model of the ABox when the TBox has nominals, and the checker tests an assertion at its node only. v0.41.0 reads DifferentIndividuals with
many members as n log n axioms instead of n² pairs (EL 154). v0.42.0 proves unsatisfiability from the TBox alone
when it has nominals, and the checker looks up labels in hash sets: 156 and 128. v0.44.0 evaluates assertions
through the adjacency rows: 158 EL; in DL ore_ont_10908 timed out under load (it takes 278 s alone, 286 s with v0.42.0).
v0.47.0 checks transitive and inverse roles over the neighbors of a node only, measured on a 128-core
server at low load, where v0.44.0 classifies 158 and 129: 158 and 130. v0.48.0 tests several classes
in one search when single tests are expensive, measured at run time: 158 and 138, run beside v0.47.0
(158 and 130) on a loaded server. v0.49.0 adds one saturation model for EL knowledge bases: against
v0.48.0 at 180 s it classifies 7 more (6 EL, 1 DL), loses none and gives the same output elsewhere
(`docs/summary/2026-12-26-el-saturation.md`). v0.50.0 stores the hierarchy sparsely: an EL ontology
with 34,600 classes that needed more than 12 GB takes 177 MB and 11 s. v0.51.0 finds the nodes of a
nominal in one pass when merging: the first-model search of ore_ont_960 goes from 42 s to 34 s with the
same steps, and against v0.50.0 every ontology up to 10,000 axioms gets the same result (EL 164, DL 138).
v0.52.0 does the same for data values: ore_ont_960 goes from 160 s to 119 s, and up to 10,000 axioms
at 300 s DL goes from 138 to 148 with none lost (EL 164 as before). v0.53.0 keeps the labels of the
rule finder as hash sets and lets the local rules start where they stopped: ore_ont_5502 goes from 202 s
to 93 s; up to 10,000 axioms DL 147 to 150 beside v0.52.0, EL 14 % faster. v0.54.0 keeps the
indexes of the two merge rules in the search state: ore_ont_960 123 s to 103 s, DL up to 10,000
axioms 16 % less time with the same results. v0.55.0 finds the new entries of a step without
counting the lists: 3 % less time in DL and 2 % in EL, the same results. v0.56.0 looks up learned
conflicts in the label hash sets of the search: DL up to 10,000 axioms 150 to 151. v0.57.0 proves EL
subsumptions with checked certificates: an unproved saturation writes the derivation, a checker proved
sound in Lean checks it, and no tableau test is run for them; every EL ontology up to 10,000 axioms
classifies, DL 151 to 152. v0.58.0 lets the EL model take nominals and disjointness, so OWL 2 EL
ontologies with individuals get their checked model without the pre-model search: 13 of the 52 EL timeouts of the full track classify (7 with v0.57.0). v0.58.1 makes the model check
faster on knowledge bases with many assertions: 24 of the 52. v0.58.2 checks the certificate in
linear time: 37 of the 52. v0.59.0 removes a quadratic step of preparation and tries a model of one
individual per type for large ABoxes: of 119 DL ontologies above 10,000 axioms that v0.52.0 did not
classify, 17 now do at 200 s (11 with v0.58.2). v0.59.1 removes a copy in the EL saturation: 49 of
the 52 EL timeouts classify. v0.60.0 merges the individuals that the EL saturation finds equal into one
node of the model: 51 of the 52. v0.61.0 probes the size of group satisfiability tests and speeds up the
chain rule: of the 119 large DL ontologies, 21 classify at 200 s (19 with v0.59.2).
v0.61.1 indexes labels for local model checks. The last of the 52 EL timeouts now classifies
within 180 seconds and agrees with ELK.

v0.62.0 uses hybrid classification on DL TBoxes. A checked EL certificate proves
subsumptions. A model built from selected inclusions must pass the checker for the
whole TBox before it can rule out any pair. Tableau search handles the remaining tests.

v0.63.0 lets two existential requirements on a functional role share one witness at the same source.
The checker validates the resulting graph against the full TBox before classification uses it.

v0.64.0 adds a checked rule combining existential and universal restrictions.
The model builder can specialize a successor for one source without changing
what other sources require of their successors.

v0.64.1 computes blocking statuses without copying the array of earlier statuses at each node.

v0.65.0 can classify inclusions of the form A ⊑ ∃r.B for a single role by grouping names
by digit. One checked graph separates every pair of distinct names. If the graph fails
the full check, classification falls back to the usual search.
For an inverse pair with atomic inclusions, a second construction uses two shared
witnesses and checks the atomic hierarchy with an EL certificate.

In v0.66.0 the tableau keeps universal restrictions in label order and remembers which nominal links already have witnesses. A merge rebuilds both indexes. The checker is unchanged.

In v0.67.0 a large ABox can use a single object and separate literal nodes. When disjoint classes rule this out, EL saturation can supply a shared node per type. Both proposals require a full model check before the assertion split.

In v0.68.0 hybrid classification can reject a graph as soon as a functional role has two targets that will remain distinct. A restricted attempt can then omit the source. The checker validates the remaining graph against the entire knowledge base.

In v0.69.0 large assertion sets can retain separate subjects for functional data properties. The checker uses an indexed value table for literal assertions and a proved hash-set implementation of the distinctness test.

In v0.70.0 the tableau records which transitive roles can carry a universal restriction along each edge direction. It reuses that list across neighboring labels. The checker still checks each propagation against the role axioms.

In v0.71.0 the classifier can try the first and last alternatives of a union in separate models. Only a checked model can rule out a subsumption. The proof search still handles unresolved pairs.

In v0.71.1 saturation stops as soon as its two queues contain more work than the iteration budget allows. On ORE 9835 this lets classification reach the tableau within 12 GiB. The task still times out.

In v0.72.0 classification can try folding repeated labels onto earlier live nodes even with inverse roles. The model checker rejects folds that violate a predecessor constraint. Unresolved individual tests retry with ancestor blocking.

In v0.73.0 each local tableau rule keeps its pending nodes in order. A new edge can complete a two-edge chain starting one hop away. A forced merge copies the new facts and edges into the search indexes. The checker stays unchanged.

In v0.74.0 Dali handles owl:topDataProperty in its OWL 2 DL position. Every data property is a subproperty of it, so the reader can discharge that inclusion even in a query.

In v0.75.0 the readers handle bounds on owl:real and accept a quoted tilde in string patterns. Rational endpoints partition irrational values into open intervals shared by premises and queries.

In v0.76.0 a query can use a datatype defined in another document with different prefixes or local RDF nodes. During classification the functional reader can drop isolated data property ranges. An undefined custom datatype that constrains an actual value still needs a definition.

Speed by version: the same 14 ORE 2015 ontologies (8 EL, 6 DL), the same machine and toolchain, the
executable built from each release tag, user CPU seconds, limit 150 s per ontology. Every finished run
gives the same answer in every version.

![user CPU per version](docs/img/2026-12-26-version-speedup.svg)

| Version | 0.17 | 0.20 | 0.24 | 0.28 | 0.29 | 0.30 | 0.34 | 0.38 | 0.45 | 0.48 | 0.49 | 0.50 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Sum over 14 ontologies (s) | 1908+ | 1274+ | 1040+ | 668 | 372 | 239 | 145 | 92 | 70 | 51 | 33 | 17 |
| Ontologies not finished in 150 s | 12 | 7 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

A "+" marks a lower bound: unfinished runs are counted as 150 s. v0.50.0 is at least 111 times faster than
v0.17.0 and 39 times faster than v0.28.0, the first version that sets the ABox aside, on these 14 small tasks.
Versions before 0.17 do not have the datatypes the task format needs and are not measured. Method, every
version and the experiments that did not help: [speed by version](docs/2026-12-26-version-speedup.md).

Dali v0.70.0 solved **298/298 EL** and **194/306 Pure DL** classification tasks.
No checked answer disagreed with the reference. The other rows show published ORE 2015 results.

| Reasoner | EL (298) | Pure DL (306) |
|---|---:|---:|
| **Dali v0.70.0** | **298** | **194** |
| ELK | 298 | — |
| Konclude | 294 | 288 |
| MORe | 294 | 247 |
| HermiT | 272 | 236 |
| FaCT++ | 244 | 200 |
| Pellet | 261 | 187 |

Both runs allowed 180 s per ontology. Dali used 12 GiB and excluded conversion to JSON.
The competition used 10 GB and included parsing. HermiT's separate 287/257 result comes
from the 10 GB run alongside Dali v0.47.0 on December 26, 2026.
[Protocol and results](docs/2026-12-25-performance-comparison.md).

The corpus is CC BY-NC-ND and is not part of the repository; see `docs/design.md` (v0.28.0).

## Layout

| File | Contents |
|---|---|
| `Dali/Syntax.lean`, `Dali/Semantics.lean` | concepts, Tarski semantics, negation normal form |
| `Dali/Data.lean` | data values, data ranges (patterns included) and the proved check for contradictory ranges |
| `Dali/Tableau.lean`, `Dali/TBox.lean` | v0.1 ALC tableau, definitorial TBox unfolding |
| `Dali/KB.lean` | knowledge bases: GCIs, role box (inclusions, transitivity, inverses), ABox as nominal GCIs |
| `Dali/Graph.lean` | finite models and the proved model checker `Graph.check_sound` |
| `Dali/EL.lean`, `Dali/Local.lean` | EL saturation model (unproved, checked); a proved check that looks only where an inclusion can fail |
| `Dali/SH.lean` | v0.2 SH tableau (`tabK_sound`) |
| `Dali/XML.lean`, `Dali/DIG.lean` | XML fragments and DIG reader/printer; explicit unsupported features |
| `Dali/Entail.lean` | entailment proofs and checked counterexamples for class and role axioms |
| `scripts/rdfxml.py`, `scripts/owl.py` | RDF/XML reader and printer, OWL mapping |
| `scripts/turtle.py`, `scripts/owlxml.py`, `scripts/manchester.py`, `scripts/syntax.py` | Turtle/N-Triples, OWL/XML and Manchester readers and printers; syntax detection |
| `scripts/stage4.py`, `scripts/dl98.py` | modularity, misc and hierarchy comparison runners |
| `scripts/stage5.py`, `scripts/functional.py` | OWL 2 test runner, functional-syntax reader |
| `scripts/datatypes.py` | literals, data ranges and the axioms that separate objects from data values |
| `scripts/xsdregex.py`, `Dali/Regex.lean` | XSD regular expressions; matching and emptiness with proofs in Lean |
| `scripts/stage3.py` | OWL 1 manifest runner |
| `Dali/KRSS.lean`, `Dali/Classify.lean` | v0.7 KRSS reader; certified classification |
| `Dali/Split.lean` | the ABox may be set aside in classification (`KB.not_sub_of_split`, disjoint union of models) |
| `scripts/ore.py`, `scripts/Reference.java`, `scripts/fetch-ore2015.sh` | ORE 2015 classification runner, HermiT/ELK reference through the OWL API |
| `Dali/Absorb.lean` | v0.6 absorption of GCIs (atoms, nominals, definitions, roles, domains); `KB.absorb_sound` |
| `Dali/SHI.lean` | completion-graph engine for SHOIQ; soundness `run_sound` and `runJump_sound` for any rule finder |
| `Dali/Family.lean`, `Ancestry.lean`, `Kin.lean`, `ABox.lean` | example ontologies and theorems |
| `Dali/Define.lean`, `Dali/Told.lean` | definitions recovered from inclusions; told subsumers |
| `OwlBench.lean` (`daliowl`) | the worker behind the command line and the suite runners |
| `scripts/dali.py`, `scripts/tour.py`, `examples/tour/` | command line and the bilingual tutorial |
| `course/`, `site/` | course sources (English and Chinese) and its home page |
| `scripts/course-*.py`, `scripts/publish-course.sh` | home page, HTML pages and technique catalogue of the course; publication |
| `skills/gene/` | procedures for recurring work, such as keeping the documents in step with the code |
| `docs/report/` | technical report |
| `docs/note/`, `docs/summary/` | design notes per change; summaries of optimization rounds and experiments |
| `Main.lean`, `Test.lean`, `JumpTest.lean`, `NNTest.lean`, `ChainTest.lean`, `RoleTest.lean`, `DataTest.lean`, `Bench.lean` | demo, randomized tests, backjump/certificate, NN, role chain, role axiom and data regressions, DL'98 benchmark |
| `docs/design.md` | design notes for every version, test results, limitations |

## Expressivity

| Version | Logic | Adds |
|---|---|---|
| 0.1 | ALC | tableau, definitorial TBox |
| 0.2 | SH | general TBox (GCIs, absorption), subset blocking, role hierarchy, transitive roles |
| 0.3 | SHI | inverse roles, completion-graph tableau with global backtracking, equality blocking |
| 0.4 | SHIQ | qualified number restrictions, pairwise blocking |
| 0.5 | SHOIQ | nominals, ABox assertions, instance and consistency checking |
| 0.6 | SHOIQ | optimization: absorption of GCIs with complex left-hand sides (role and domain absorption) |
| 0.7 | SHOIQ | KRSS reader, certified classification, the DL'98 TBox benchmark |
| 0.8 | SHOIQ | XML/DIG readers and printers; Pellet KRSS and DIG suite runners |
| 0.9 | SHOIQ | dependency-directed backjumping with checked refutation trees |
| 0.10 | SHOIQ | OWL 1 RDF/XML subset, entailment and consistency checks |
| 0.11 | SHOIQ | indexed model checking, certificate reuse, told subsumers and checked model merging |
| 0.12 | SHOIQ | NN rule; W3C OWL 2 test runner and functional-syntax reader |
| 0.13 | SHOIQ + chains | role chains r₁ ∘ … ∘ rₙ ⊑ t in the KB, conclusions and OWL readers |
| 0.14 | SROIQ | Self, reflexive, irreflexive, asymmetric and disjoint roles, top and bottom roles |
| 0.15 | SROIQ(D) | numbers, strings, booleans and floats; data ranges, facets and data property axioms |
| 0.16 | SROIQ(D) + keys | keys for named individuals, translated to concept inclusions |
| 0.17 | SROIQ(D) + keys | dates with times, XML literals, finite string patterns; the rest of the OWL 2 test syntax |
| 0.18–0.24 | SROIQ(D) + keys | search and checker optimizations: ordering, incremental graph view, checked conflict learning, anywhere blocking |
| 0.25–0.27 | SROIQ(D) + keys | Turtle, N-Triples, OWL/XML and Manchester syntax; the rest of the OWL 2 datatype map; checked models with large numbers |
| 0.28–0.39 | SROIQ(D) + keys | classification of real ontologies (ORE 2015): ABox set aside with a proof, traversal, faster model checker, pre-model reuse |
| 0.40 | SROIQ(D) + keys | command line with counter-models, bilingual tutorial |
| 0.41 | SROIQ(D) + keys | readers: DifferentIndividuals and AllDifferent with many members as binary digits on fresh names |
| 0.42 | SROIQ(D) + keys | unsatisfiability from the TBox alone (monotonicity), label hash sets in the checker |
| 0.43 | SROIQ(D) + keys | sparse candidate rows in classification |
| 0.44 | SROIQ(D) + keys | checker: assertions evaluated through the adjacency rows |
| 0.45 | SROIQ(D) + keys | axioms indexed by the name they need: relevant axioms and defined names without a scan of the whole knowledge base |
| 0.46 | SROIQ(D) + keys | hash indexes for turning inclusions into definitions (`KB.define`) |
| 0.47 | SROIQ(D) + keys | transitive and inverse roles checked over neighbors; memoized role closures in the adjacency rows |
| 0.48 | SROIQ(D) + keys | group satisfiability tests, used when timing shows they pay |
| 0.49 | SROIQ(D) + keys | one saturation model for EL knowledge bases |
| 0.50 | SROIQ(D) + keys | sparse hierarchy and candidate rows |
| 0.51 | SROIQ(D) + keys | the nodes of each nominal found in one pass by the merge rule |
| 0.52 | SROIQ(D) + keys | the nodes of each data value found in one pass by the value merge rule |
| 0.53 | SROIQ(D) + keys | rule finder: labels as hash sets, a cursor per node for the local rules |
| 0.54 | SROIQ(D) + keys | the indexes of the merge rules kept in the search state |
| 0.55 | SROIQ(D) + keys | new entries of a step found without counting the lists |
| 0.56 | SROIQ(D) + keys | learned conflicts looked up in the label hash sets |
| 0.57 | SROIQ(D) + keys | checked certificates for EL subsumptions |
| 0.58 | SROIQ(D) + keys | EL model with nominals and disjointness |
| 0.59 | SROIQ(D) + keys | ABox abstraction, preparation in linear time |
| 0.60 | SROIQ(D) + keys | nominal merging in the EL model |
| 0.61 | SROIQ(D) + keys | probed group size, faster chain rule |
| 0.62 | SROIQ(D) + keys | hybrid classification with checked models of DL TBoxes |
| 0.63 | SROIQ(D) + keys | shared witnesses for functional roles |
| 0.64 | SROIQ(D) + keys | universal restrictions in certificates and model proposals |
| 0.65 | SROIQ(D) + keys | compact existential models |
| 0.66 | SROIQ(D) + keys | incremental neighbor scans |
| 0.67 | SROIQ(D) + keys | checked singleton and shared type models |
| 0.68 | SROIQ(D) + keys | early rejection of functional collisions |
| 0.69 | SROIQ(D) + keys | indexed literal checks |
| 0.70 | SROIQ(D) + keys | transitive superrole index |
| 0.71 | SROIQ(D) + keys | checked models for unions |
| 0.71.1 | SROIQ(D) + keys | stop over-budget saturation |
| 0.72 | SROIQ(D) + keys | speculative subset blocking |
| 0.73 | SROIQ(D) + keys | ordered pending nodes |
| 0.74 | SROIQ(D) + keys | top data superproperty |
| 0.75 | SROIQ(D) + keys | real bounds and pattern escapes |
| 0.76 | SROIQ(D) + keys | datatype definitions across documents |

Details per version: [CHANGELOG.md](CHANGELOG.md).

Known limitations: nominals + inverses + number restrictions may still give *unknown*;
number restrictions should be on simple roles (not checked); termination and completeness are not proved.
See `docs/design.md`.

## Roadmap

- Speed on real ontologies: EL saturation for large TBoxes, cheaper classification, blocking with
  inverses and number restrictions.
- Large cardinalities (five WebOnt tests): an algebraic treatment of number restrictions.

See [the roadmap](docs/2026-12-24-roadmap.md), the [work report](docs/2026-12-24-work-report.md)
(v0.26.0, with later updates) and the [technical report](docs/report/dali.tex).

## Related work

- [VEL](https://arxiv.org/abs/2412.08739): a formally verified OWL 2 EL reasoner in Coq.
- [lean-sroiq-sdd](https://github.com/bio-ontology-research-group/lean-sroiq-sdd): Lean
  formalization of EL reasoning; [arXiv 2608.17741](https://arxiv.org/abs/2608.17741) covers a
  consequence-based calculus for ALCHOQ.
- [KM](https://arxiv.org/abs/2612.07506): an OWL 2 DL reasoner in Rust and Lean 4,
  written by coding agents, with partial Lean proofs.
- Verified ALC tableaux in Isabelle and PVS.

## Lineage

Dali Reasoner continues *Phoenix*, an unfinished federated ALC tableau reasoner begun in 2006 at
Iowa State University.

## Author

Dali Reasoner is developed by [Jie Bao](https://github.com/baojie), with coding agents.
He was a member of the W3C OWL Working Group that produced OWL 2 and an editor of the
[OWL 2 Web Ontology Language Quick Reference Guide](https://www.w3.org/TR/owl2-quick-reference/),
a W3C Recommendation. His PhD work at Iowa State University was on modular ontologies and
distributed description logic reasoning (Package-based Description Logics); he then worked on
semantic web and description logics at Rensselaer Polytechnic Institute's Tetherless World
Constellation. Phoenix, the federated tableau reasoner this project continues, comes from that work.

## License

[Apache License 2.0](LICENSE).
