# Dali Reasoner

**A description logic reasoner for OWL, written in Lean 4, whose every answer comes with a proof.**

> Status: pre-release, v0.39.0 (OWL 2 DL without owl:topDataProperty and facets on owl:real; all five
> OWL 2 syntaxes). Migrated from
> an internal prototype; its history is kept.

## Why "Dali"

*Dàlǐ* is the Court of Judicial Review (*Dàlǐ Sì*) of imperial China, the highest
court of appeal: it examined the evidence and handed down the final ruling. The syllable *lǐ*
also means *reason*. A reasoner should do the same thing: weigh the axioms and give a verdict that
can be checked.

## What makes it different

Most OWL reasoners ask you to trust the implementation. Dali Reasoner does not:

- **"Unsatisfiable" / "subsumption holds"** comes with a kernel-checked proof. The proof holds in
  *every* interpretation that satisfies the knowledge base.
- **"Satisfiable" / "subsumption does not hold"** comes with a finite counter-model. The kernel
  checks that this model satisfies *every* axiom of the knowledge base.

The reasoner itself may still have bugs, but a wrong answer cannot carry such a certificate. When the
reasoner cannot decide within its budget, it says *unknown*; it does not guess. Termination and
completeness are not proved, so in some cases the answer is *unknown*. Soundness, both of the
proofs and of the counter-models, is guaranteed.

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

`isSubK` is the SH engine; `isSubI` / `isSatI` is the completion-graph engine for SHOIQ.

## Build and run

The reasoner requires Lean 4.36 (see `lean-toolchain`) with no additional Lean libraries.
The Stage 1 and Stage 3 suite runners use Python 3.9 or later with the standard library.

```
lake build          # compile and check every proof (about a minute; the examples run the reasoner in the kernel)
lake exe dali       # demo: 32 questions over five example ontologies, with proofs or counter-models
lake exe dalijumptest # backjump and adversarial certificate checks
lake exe dalitest   # randomized tests: 24,000 cases, differential and model-checked (about 30 s)
scripts/fetch-dl98.sh && scripts/dl98.sh   # DL'98 TBox benchmark (data downloaded, not vendored)
scripts/fetch-pellet-data.sh && scripts/stage1.sh  # Pellet krss-tests and dig-test
scripts/stage3.sh   # Liebig and WebOnt, using the same Pellet download
scripts/stage4.sh   # modularity and misc, using the same Pellet download
scripts/fetch-owl2.sh && scripts/stage5.sh  # W3C OWL 2 tests (Direct Semantics, species DL)
scripts/syntaxes.sh && python3 scripts/stage5.py --syntax ttl  # the same from Turtle (or owx, omn, ofn)
scripts/fetch-rdf-tests.sh && python3 scripts/rdftests.py  # W3C Turtle and N-Triples tests
scripts/fetch-ore2015.sh && python3 scripts/ore.py reference --track el/classification --reasoner elk \
  && python3 scripts/ore.py run --track el/classification --reference elk   # ORE 2015 (21 GB unpacked)
lake exe dalinntest # NN rule regressions
lake exe dalichaintest # role chains
lake exe daliroletest # Self and role axioms
lake exe dalidatatest # data values
lake exe dalidefinetest # definitions among inclusions
lake build daliowl && PYTHONPATH=scripts python3 -B -m unittest discover -s tests  # no data download needed
# Suite scripts apply a 12 GiB memory cap.
```

Real ontologies: ORE 2015 classification (v0.38.0, ontologies up to 10,000 axioms, 300 s each, 4 in parallel)

| Track | Reference | Same hierarchy | Different | Timeout | Unsupported | Partial |
|---|---|---:|---:|---:|---:|---:|
| EL (165) | ELK | 153 | 0 | 12 | 0 | 0 |
| DL (165) | HermiT | 127 | 0 | 33 | 4 | 1 |

"Same hierarchy" means the same subsumptions (all pairs, not only direct ones) and unsatisfiable
classes as the reference, with every subsumption proved and every non-subsumption refuted by a
checked or proved model. v0.27.0 had 144 and 101. v0.28.0 set the ABox aside, with a proof that it
may be (`Dali/Split.lean`): 147 and 110. v0.29.0 needs fewer tests and checks only the axioms a
model can violate: 150 and 112, and the ontologies both versions classify take 1,059 s instead of
3,015 s (EL) and 2,270 s instead of 3,157 s (DL). The median time of a classified ontology is 1.4 s; the
timeouts are TBoxes with nominals, hard single tests in SRIF and SHOIN(D) ontologies, and large
TBoxes with many tests. Unsupported: rdfs:Literal as a datatype (2), owl:topDataProperty, SWRL.
v0.35.0 classifies 4 more DL ontologies (116). v0.38.0 (with v0.36.0) classifies 153 and 127: tests
start from the model of the ABox when the TBox has nominals, and the checker tests an assertion at its node only.

Under the ORE 2015 competition protocol (all 298 EL and 306 DL ontologies, 180 s, 10 GB), Dali
v0.35.0 solves 184 EL and 89 DL ontologies with no different answer. On the same machine, HermiT
solves 272 and 248 and ELK 298 (published: HermiT 272 and 236, ELK 298, Konclude 294 and 288).
No ontology over 100,000 axioms finishes. Details: `docs/2026-12-25-performance-comparison.md`.
The corpus is CC BY-NC-ND and is not part of the repository; see `docs/design.md` (v0.28.0).

Stage 5 results so far (v0.27.0, 15 seconds per test, from RDF/XML)

| W3C OWL 2 status | Pass | Wrong | Unknown | Timeout | Unsupported |
|---|---:|---:|---:|---:|---:|
| Approved (350) | 350 | 0 | 0 | 0 | 0 |
| Extracredit (31) | 21 | 0 | 5 | 4 | 0 |
| Proposed (9) | 9 | 0 | 0 | 0 | 0 |
| No status (21) | 21 | 0 | 0 | 0 | 0 |

Rows are reasoning tasks; one test case can contribute several. Extracredit also has one erratum,
description-logic-909. With all syntaxes run in parallel, the two wine consistency checks of
Approved can exceed 15 s; run alone they pass. 71 tasks passed through both the RDF/XML and the
functional-syntax reader. From the OWL API's Turtle, OWL/XML, Manchester and functional syntax the
results are the same, with no wrong answer, except for tasks the OWL API fails to convert (see
`docs/design.md`, v0.25.0).

Stage 4 results (v0.26.0)

| Suite | Validated | Wrong | Unknown | Timeout | Unsupported | Unscored |
|---|---:|---:|---:|---:|---:|---:|
| DL'98 (300 s per ontology) | 31 | 0 | 0 | 0 | 0 | 0 |
| Modularity (60 s per worker call) | 6 | 0 | 0 | 0 | 3 | 0 |
| Misc (60 s per worker call) | 6 | 0 | 0 | 1 | 21 | 47 |

Of 31 DL'98 hierarchies, 29 match exactly. Two more match after checking the
[documented equivalences](tests/known-errata.md) and comparing every row again.
The runner retains raw results in `data/dl98/results/`. The target was 28.

The modularity tests for miniTambis, koala, SWEET, Galen, wine and MechanicalEngineering passed. The 47
unscored misc inputs (45 checked models and two checked inconsistencies) have no independent
expected result. See `data/stage4-results/` for
per-input reports after running `scripts/stage4.sh`.

Stage 3 results (v0.27.0, 120 seconds per test)

| Suite | Pass | Wrong | Unknown | Timeout | Unsupported |
|---|---:|---:|---:|---:|---:|
| Liebig (31) | 31 | 0 | 0 | 0 | 0 |
| WebOnt reasoning (281) | 182 | 0* | 5 | 1* | 92 |
| WebOnt import entailments (3) | 1 | 0 | 0 | 0 | 2 |
| Other WebOnt test types (22) | 0 | 0 | 0 | 0 | 22 |

\* Two tests expect a wrong answer (see the [errata](tests/known-errata.md)). `description-logic/Manifest909`
expects an inconsistency, and the reasoner gives a checked one-element model. `miscellaneous/Manifest010`
expects an entailment that does not hold; the checked countermodel takes about 115 s, close to the
limit, and is counted as the timeout in the table.

The runner checks consistency and positive and negative entailment for OWL 1 DL without
annotation entailments. A counterexample identifies one failed axiom and its witness in a checked model.
Proofs cover the KB as translated. The RDF/XML reader and OWL mapping are unverified.
Each supported input round-trips through the printer. Of the 92 unsupported WebOnt
reasoning tests, 82 require OWL Full; the others involve annotation entailments, rdfs:Class
and user-defined XSD datatypes. Seven tests with large cardinalities are still unknown (the expansion
budget). The three Extracredit timeouts are the consistency checks of WebOnt description-logic 662 to 664;
wine (miscellaneous 001 and 002) takes 13 to 17 seconds and can time out on a loaded machine.
See [the design notes](docs/design.md) for the individual timeouts and limitations.

Stage 2 results (v0.9.0, 300 seconds per ontology):

| Suite | Pass | Wrong | Unknown | Timeout | Unsupported |
|---|---:|---:|---:|---:|---:|
| DL'98 (including the documented ckb-gcis erratum) | 21 | 0 | 0 | 10 | 0 |

All 18 baseline completions remain; `bike1`, `bike3`, and `platt` now finish. The 28-of-31
performance target remains unmet. On bike1 C41, search falls from 7,130 to 267 rule proposals.
All 24,000 random-test counts and the demo output are unchanged. Semantic branching and
closed-refutation reuse were tested and remain disabled; neither adds a completion.

Stage 1 results (v0.8.0, 300 seconds per test):

| Suite | Pass | Wrong | Unknown | Timeout | Unsupported |
|---|---:|---:|---:|---:|---:|
| Pellet krss-tests (5 ontologies) | 5 | 0 | 0 | 0 | 0 |
| Pellet dig-test (49 queries in 27 KBs) | 45 | 0 | 3 | 0 | 1 |

The three unknowns are non-finite-model examples (`t5`, `t5f`, `t5x`). The namespace fixture
`fact1-prefixed` is explicitly unsupported by the small XML reader. Every supported DIG
fixture passes a KB/query printer round-trip check. Raw reports stay in `data/`.

## Layout

| File | Contents |
|---|---|
| `Dali/Syntax.lean`, `Dali/Semantics.lean` | concepts, Tarski semantics, negation normal form |
| `Dali/Data.lean` | data values, data ranges (patterns included) and the proved check for contradictory ranges |
| `Dali/Tableau.lean`, `Dali/TBox.lean` | v0.1 ALC tableau, definitorial TBox unfolding |
| `Dali/KB.lean` | knowledge bases: GCIs, role box (inclusions, transitivity, inverses), ABox as nominal GCIs |
| `Dali/Graph.lean` | finite models and the proved model checker `Graph.check_sound` |
| `Dali/SH.lean` | v0.2 SH tableau (`tabK_sound`) |
| `Dali/XML.lean`, `Dali/DIG.lean` | XML fragments and DIG reader/printer; explicit unsupported features |
| `Dali/Entail.lean` | entailment proofs and checked counterexamples for class and role axioms |
| `scripts/rdfxml.py`, `scripts/owl.py` | RDF/XML reader and printer, OWL mapping |
| `scripts/turtle.py`, `scripts/owlxml.py`, `scripts/manchester.py`, `scripts/syntax.py` | Turtle/N-Triples, OWL/XML and Manchester readers and printers; syntax detection |
| `scripts/stage4.py`, `scripts/dl98.py` | modularity, misc and hierarchy comparison runners |
| `scripts/stage5.py`, `scripts/functional.py` | OWL 2 test runner, functional-syntax reader |
| `scripts/datatypes.py` | literals, data ranges and the axioms that separate objects from data values |
| `scripts/xsdregex.py`, `Dali/Regex.lean` | XSD regular expressions; matching and emptiness with proofs in Lean |
| `scripts/stage3.py`, `OwlBench.lean` | OWL 1 manifest runner and Lean worker |
| `Dali/KRSS.lean`, `Dali/Classify.lean` | v0.7 KRSS reader; certified classification |
| `Dali/Split.lean` | the ABox may be set aside in classification (`KB.not_sub_of_split`, disjoint union of models) |
| `scripts/ore.py`, `scripts/Reference.java`, `scripts/fetch-ore2015.sh` | ORE 2015 classification runner, HermiT/ELK reference through the OWL API |
| `Dali/Absorb.lean` | v0.6 absorption of GCIs (atoms, nominals, definitions, roles, domains); `KB.absorb_sound` |
| `Dali/SHI.lean` | completion-graph engine for SHOIQ; soundness `run_sound` and `runJump_sound` for any rule finder |
| `Dali/Family.lean`, `Ancestry.lean`, `Kin.lean`, `ABox.lean` | example ontologies and theorems |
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
| 0.18 | SROIQ(D) + keys | optimization: order of disjunctions and of their sides, second search order |
| 0.19 | SROIQ(D) + keys | optimization: the rule finder remembers nodes without applicable rules |
| 0.20 | SROIQ(D) + keys | optimization: definitions among inclusions, tables shared by all questions about a KB |
| 0.21 | SROIQ(D) + keys | optimization: indexed TBox in the proof checker, table of different individuals |
| 0.22 | SROIQ(D) + keys | optimization: graph view updated step by step, proofs rebuilt once |
| 0.23 | SROIQ(D) + keys | optimization: disjunctions of recent conflicts first |
| 0.24 | SROIQ(D) + keys | optimization: checked learning from conflicts, blocking by any node without inverse roles |
| 0.25 | SROIQ(D) + keys | Turtle, N-Triples, OWL/XML and Manchester syntax |
| 0.26 | SROIQ(D) + keys | the rest of the OWL 2 datatype map: string types, patterns, lengths, language ranges, binary data, URIs, datatype definitions; counting data values with proofs |
| 0.27 | SROIQ(D) + keys | checked models for KBs with large numbers, data successors up to 4,097; WebOnt 909 shown to be a test error |
| 0.28 | SROIQ(D) + keys | ORE 2015 classification benchmark; optimization: the ABox set aside in classification, with a proof |
| 0.29 | SROIQ(D) + keys | optimization: classification traversal with inherited superclasses; the model checker skips axioms no node can violate and visits neighbors only |
| 0.30 | SROIQ(D) + keys | optimization, profile-driven: short shared names in the front end; the nominal lookup of the indexed checker once per concept, not once per node |
| 0.31 | SROIQ(D) + keys | optimization: candidate refinement reads the labels of a node instead of testing every name |
| 0.32 | SROIQ(D) + keys | optimization: the model checker collects the labels of a graph once to find the axioms no node can violate |
| 0.33 | SROIQ(D) + keys | optimization: classification tests a set of labels, not every model, to know a name satisfiable |
| 0.34 | SROIQ(D) + keys | optimization: the indexed checker evaluates ∃ and ∀ by walking each adjacency row once |
| 0.35 | SROIQ(D) + keys | optimization: ∃r.C is met by a neighbor where C is true by its label (a disjunct is enough); the readers drop r ⊑ owl:topObjectProperty |
| 0.36 | SROIQ(D) + keys | optimization: the indexed checker tests role inclusions and transitivity through the adjacency rows when a row is shorter than the graph |
| 0.37 | SROIQ(D) + keys | optimization: the check for a nominal at two nodes no longer copies its table at every fact |
| 0.38 | SROIQ(D) + keys | optimization: pre-model reuse for TBoxes with nominals; ∃r.{o} as an edge to the node of o; assertions checked at their node |
| 0.39 | SROIQ(D) + keys | optimization: the search removes duplicates from neighbor lists in one pass with a set |

Known limitations: nominals + inverses + number restrictions may still give *unknown*;
number restrictions should be on simple roles (not checked); termination and completeness are not proved.
See `docs/design.md`.

## Roadmap

- OWL 2 DL: owl:topDataProperty and facets on owl:real (no test of the W3C suite uses either).
- Large cardinalities, speed, optimizations from other reasoners and a GPU assessment: see
  [the roadmap](docs/2026-12-24-roadmap.md).
- A summary of the work so far: [work report](docs/2026-12-24-work-report.md).
- Optimizations from established reasoners such as Pellet, FaCT++ and HermiT: finer dependency tracking,
  semantic branching and reuse of closed refutations.
- Standard test suites: the W3C OWL 2 conformance tests and the rest of the Pellet test data.
- OWL 2 front end: reading ontologies in the standard syntaxes.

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
