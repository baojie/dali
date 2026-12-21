# Plan: supporting the standard test suites one by one

Date: 2026-12-19. Status at the time of writing: v0.7.0, which runs the DL'98 TBox benchmark
(18 of 31 ontologies classified within 300 s, all of them correct).

## Principles

- **No wrong answers.** A test fails only by "unknown", a timeout or "unsupported". Every
  disagreement with an expected result is either a reasoner bug, fixed before the stage counts as
  done, or an error in the test data. Errors in the test data are recorded with the proof in
  `tests/known-errata.md`. The ckb-gcis LICENSED-VEHICLE ≡ VEHICLE case is the first one.
- **The checker vouches for answers, not for readers.** Each new reader (DIG, RDF/XML, OWL
  functional syntax) is unverified code. The certificates hold for the KB as read, so a reader bug
  shows up as a disagreement, not as a false certificate. Each reader gets a printer, and its tests
  check that reading what the printer writes gives back the same KB.
- **Unsupported input is reported, not guessed.** A test that needs a feature Dali Reasoner lacks
  (datatypes, SWRL, complex role inclusions before they exist) is counted as "unsupported", with the
  feature named. It does not become "unknown" or a silent skip.
- **Data is fetched, never vendored.** `scripts/fetch-dl98.sh` becomes `scripts/fetch-pellet-data.sh`,
  a sparse checkout of Pellet's whole `test/data`. The W3C suite gets its own fetch script. Everything
  goes into the gitignored `data/`.
- **One report format.** Each suite runner prints one line per test (name, expected, answer,
  time, certificate kind) and a summary with five counts: pass, wrong, unknown, timeout and
  unsupported. The summaries go into `docs/design.md` and the README.
- **One minor version per stage** (see `CLAUDE.md`). A stage is done when its suite runs and the
  wrong count is 0. Lower unknown and timeout counts are a goal for later stages, not a condition.

## Inventory

| Suite | Size | Format | What is checked | Needs |
|---|---|---|---|---|
| Pellet `dl-benchmark/tbox` (DL'98) | 31 ontologies | KRSS `.tkb` + `.tree` | classification | done in v0.7; the rest needs backjumping |
| Pellet `krss-tests` | 5 ontologies | KRSS `.tkb` + `.tree` | classification | nothing new |
| Pellet `dig-test` | 27 KBs with queries | DIG 1.1 XML | satisfiability and subsumption queries, expected answers in the query ids | XML and DIG readers |
| Pellet `liebig-tests` | 31 manifest tests (29 positive entailment, 1 consistency, 1 inconsistency) | OWL RDF/XML | entailment, consistency | RDF/XML reader, OWL mapping, entailment checking |
| Pellet `owl-test` (W3C OWL 1 WebOnt) | 46 feature groups; 101 positive and 21 negative entailment, 80 consistency, 79 inconsistency tests | RDF/XML + manifests | per test type | as above, plus manifests, `owl:imports`, datatypes |
| Pellet `modularity`, `misc` | 9 real ontologies with conclusions (koala, wine, galen, SUMO, …); 75 small files | RDF/XML, Turtle | entailment of the conclusions; consistency | as above; galen and SUMO need speed |
| W3C OWL 2 conformance tests | 489 test cases, about 380 in scope (see stage 5) | RDF/XML (all), functional syntax (about a fifth) | consistency, inconsistency, positive and negative entailment | the RDF/XML reader of stage 3, the rest of SROIQ, datatypes |
| Pellet `sparql*`, `query`, `swrl*`, `annotations`, `concurrency` | about 1100 files | SPARQL, SWRL | queries and rules | out of scope: not DL reasoning |

## Stages

### Stage 1 (v0.8): krss-tests and dig-test, the suites that need no new logic

- **krss-tests**: run them with `dalibench` and add them to the fetch script. One day.
- **dig-test**: write a small XML tokenizer (elements, attributes, text; no DTDs or namespaces)
  and a DIG 1.1 reader for the tells (`defconcept`, `impliesc`, `equalc`, `disjoint`, role
  declarations with `inverse`, `transitive`, `functional`, `parent`) and for the asks
  (`satisfiable`, `subsumes`). The expected answer is in the query id (`true1`, `false2`). The KBs
  are the classic SHIQ sat tests (FaCT, Heinsohn and others), so the suite tests correctness, not
  speed. Unknowns are likely on inverse plus number-restriction cases, the same class as in the
  random tests.
- Done when both suites run with 0 wrong.

### Stage 2 (v0.9): dependency-directed backjumping, for the rest of DL'98

Not a new suite but the prerequisite for the 13 DL'98 ontologies that time out: bike1–9,
embassi-3, fss-gcis, platt and uml-2.

- Label every concept in the completion graph with the set of branch points it depends on. On a
  clash, jump back to the most recent branch point in the clash's dependency set instead of the
  most recent branch point overall. This is search code only: `exec` and the certificates do not
  change. The unsatisfiability proof is still a tree of checked steps. Branches that are jumped over
  must not appear in that tree, so the proof is rebuilt from the steps that were used.
- Then retry semantic branching (tried in v0.7: it halved the slowest `bio` tests but finished no
  new ontology, and it changes random-test counts) and the "unknown"-free subset of caching.
- Done when the random-test counts are unchanged or every change is explained, and DL'98 is rerun.
  Target: at least 28 of 31.

### Stage 3 (v0.10): RDF/XML and OWL, for liebig-tests and owl-test

- **RDF/XML reader** for the subset these tests use: `rdf:Description`, typed nodes, `rdf:about`,
  `rdf:ID`, `rdf:resource`, `rdf:nodeID`, `rdf:parseType="Collection"`, literals, XML entities, `xml:base`.
  This is the largest piece of unverified code in the plan, and its tests use the triple outputs of
  the WebOnt suite where they exist.
- **OWL mapping** from triples to `KB`: classes, restrictions, `intersectionOf`, `unionOf`,
  `complementOf`, `oneOf`, `subClassOf`, `equivalentClass`, `disjointWith`, property axioms
  (subproperty, inverse, transitive, functional, inverse functional, domain, range,
  `sameAs`/`differentFrom`), individuals and their assertions. Anything else counts as unsupported.
- **Entailment checking**: turn each conclusion axiom into a consistency question. C ⊑ D becomes
  C ⊓ ¬D unsatisfiable, a : C becomes KB + a : ¬C inconsistent, and so on. A positive entailment is
  certified by unsatisfiability proofs; a negative one by a checked model of the premises in which
  the conclusion fails. The latter needs a model-side check of the conclusion axiom (like
  `CModel.refute`), proved once per axiom kind.
- **owl-test manifests**: read the test type, premise and conclusion documents, and `otest:level`.
  Run the DL- and Lite-level tests; count OWL Full tests and tests with datatypes as unsupported.
- Done when liebig-tests and the in-scope owl-test tests run with 0 wrong.

### Stage 4 (v0.11): real ontologies, modularity and misc

koala, wine, miniTambis, OWL2Primer, MechanicalEngineering, sio, SWEET, galen and SUMO, each with
a conclusions file. Galen and SUMO are the first large ontologies (thousands of classes), so this
stage is mostly about speed:

- caching of satisfiability results across classification queries (sound because each cached
  answer keeps its certificate),
- model merging and told subsumers in `classify`,
- faster model checking (roadmap item 2: extensions computed bottom up, adjacency lists in
  `roleB`; needs new proofs), because checking large models is already a visible cost.

The Stage 4 release covers the performance changes and reports every input. Require the
supported small ontologies to pass and record measured bottlenecks for Galen and SUMO.
Keep inputs requiring Stage 5 language features in the suite, list the unsupported
features, and rerun those inputs as support lands. Full small-ontology acceptance
remains open until those inputs pass.

### Stage 5 (v0.12 and later): the W3C OWL 2 conformance tests

- **Where the tests are.** The OWL Working Group kept its test cases in a wiki: first at
  km.aifb.uni-karlsruhe.de, then, from September 2009, at owl.semanticweb.org (announced on
  public-owl-wg, 2009-09-24, "New URL for OWL test case site"). That site no longer answers. W3C
  keeps a frozen copy, linked from https://www.w3.org/2009/owl-test-cases: the directory
  https://www.w3.org/2009/11/owl-test/ with `all.rdf` (3 MB, 489 test cases, with the ontologies
  embedded as literals) and per-type and per-profile subsets (`type-consistency.rdf`,
  `syntax-dl.rdf`, `semantics-direct.rdf`, …). The vocabulary is described in the OWL 2
  Conformance document (https://www.w3.org/TR/owl2-conformance/). The fetch script downloads
  `all.rdf` from there.
- **What is in scope.** Tests with status Approved or Extracredit, species DL and the direct
  semantics: 169 consistency, 97 inconsistency, 75 positive and 9 negative entailment tests
  (Approved), plus 31 Extracredit. Proposed tests (86) and tests without a status (22) are run but
  reported separately; they never became normative.
- **Syntax.** Every test has RDF/XML. Only about a fifth (78 of the in-scope Approved tests) also
  have functional syntax. So the RDF/XML reader of stage 3 is the main input path here as well.
  The functional-syntax reader is added afterwards, and the two readers are cross-checked on the
  tests that have both.
- **Reference results.** The Working Group published the results of FaCT++, HermiT and Pellet on
  every test (https://www.w3.org/2007/OWL/wiki/Test_results, produced 2009-12-14; 266 approved OWL 2
  DL tests). A test that all three failed is checked by hand before it counts against Dali Reasoner.
  The WG process was that a test contradicting the specification is reported and then deleted by an
  erratum. Dali Reasoner's errata file records any such case it finds, with the proof.
- **Features** taken in this order, each with a minor version, from the roadmap: the NN rule,
  complex role inclusions (r∘s ⊑ t, with automata for ∀), Self, irreflexive, asymmetric and
  disjoint roles, keys. Then a datatype checker for the XSD datatypes these tests use (integers and
  strings with facets first), which brings Dali Reasoner from SROIQ to SROIQ(D).
- The suite is run after every feature version. The unsupported count, by feature, shows what is
  left.

### Out of scope

SPARQL, SPARQL-DL, conjunctive queries, SWRL, annotations and concurrency. These belong to a query
or rule layer above the reasoner, not to the reasoner.

## Order and rough sizes

| Stage | Version | Main work | Size |
|---|---|---|---|
| 1 | 0.8 | krss-tests; XML and DIG readers | small |
| 2 | 0.9 | backjumping | medium |
| 3 | 0.10 | RDF/XML, OWL mapping, entailment, manifests | large |
| 4 | 0.11 | caching, model merging, faster model checking | large |
| 5 | 0.12+ | OWL 2 test harness, functional syntax, the rest of SROIQ, datatypes | largest, several versions |

Stages 1 and 2 are independent and can be done in either order. Stage 3 does not depend on stage 2,
but its real-world ontologies will time out without it.
