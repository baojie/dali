# Changelog

All notable changes to this project are documented in this file.
The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
Versions 0.1.0 through 0.5.0 were developed as an internal lab prototype; their history is preserved
in git. Design notes for each version are in [docs/design.md](docs/design.md).

## [Unreleased]

### Changed
- `scripts/tour.py` asks for the language at the start when `--lang` is not given; the default is
  the one inferred from the locale.
- The tour also asks a question with `sub`, the one command it did not show.
- Course: the tableau lecture shows expansions, search trees, blocking and merging in figures; the Lean
  lecture explains every code block; OWL is presented as one language.
- Course: all lectures rewritten at the depth of a graduate course, with background, proofs, worked
  examples, figures and exercises (notes 265 pages, 1132 slide pages per edition), then
  checked against the Description Logic Handbook and every reference verified online. See
  `docs/summary/2026-12-25-course-expansion.md`.
- Course and README brought up to the current code: duplicate removal of 0.39, the parallel experiment,
  counter-models on the command line.

- Course, technical report, work report and design notes brought up to 0.47.0.

### Added
- A book edition of the lecture notes in both languages (`course/<lang>/book.tex`).
- A public course in English and Chinese, "Optimization Techniques for Ontology Reasoners": 19 lectures
  with notes and slides in `course/`, a catalogue of 71 techniques with the Dali version that first has each,
  and the site https://dali.baojie.dev with HTML pages and PDFs (`scripts/course-site.py`,
  `course-web.py`, `course-catalogue.py`, `publish-course.sh`).
- All slide decks of an edition in one PDF with a cover and a list of lectures (`course/<lang>/slides-all.tex`).
- Tag `v0.1.0` on the original 0.1.0 commit.
- `skills/gene/DOC1-docs-follow-code.md`: how tutorial, course, README and changelog are kept in step with
  the code.

## [0.76.0] - 2027-01-02

### Added
- Resolve datatype definitions in the document where they occur. Check nested cycles. For named-class classification, omit isolated data property ranges in the functional reader.
- Updated the OWL examples and slides in both languages.

## [0.75.0] - 2027-01-02

### Added
- Lower owl:real bounds to rational comparisons and disjoint irrational intervals shared by premises and goals. Accept an escaped literal tilde in a pattern for compatibility with ORE 9600.
- Updated the OWL examples and slides in both languages.

## [0.74.0] - 2027-01-02

### Added
- Both normalization paths discharge subproperty inclusions into owl:topDataProperty in premises and conclusions.
- Updated the OWL examples and slides in both languages.

## [0.73.0] - 2027-01-02

### Added
- The memoized rule finder visits ordered sets of pending nodes, indexes domains in both directions, and updates the view incrementally for forced merges. Two-edge chains revisit nearby starts.
- Updated the architecture case study and slides in both languages.

## [0.72.0] - 2027-01-02

### Added
- During classification, try subset blocking on inverse roles without role chains or pre-model search. Validate each proposed model and fall back to ancestor blocking on an unresolved single query.
- Updated the tableau case study and slides in both languages.

## [0.71.1] - 2027-01-02

### Fixed
- EL saturation stops when the facts already enqueued cannot fit in its iteration budget. This prevents an out-of-memory failure on ORE 9835. Classification still times out.
- Updated the saturation case study and slides in both languages.

## [0.71.0] - 2027-01-02

### Added
- Classification tries two EL model proposals for TBoxes with unions. It checks each graph against the original knowledge base before using it to rule out subsumptions.
- Updated the saturation case study and slides in both languages.

## [0.70.0] - 2027-01-02

### Added
- The tableau indexes transitive superroles by edge role and direction, preserving the order of rule proposals.
- Updated the architecture case study and slides in both languages.

## [0.69.0] - 2027-01-01

### Added
- A new proposal saturates object assertions separately before attaching literals. The checker uses proved value indexes and a proved hash-set test for distinct values.
- Updated the ABox case study and slides in both languages.

## [0.68.0] - 2027-01-01

### Added
- Hybrid model search can abandon a positive projection on a permanent functional collision. Restricted saturation skips excluded sources and still propagates their exclusion to predecessors.
- Updated the saturation case study and slides in both languages.

## [0.67.0] - 2027-01-01

### Added
- Large ABoxes can share one object across all names or assign names directly to saturated representatives. The full knowledge base must accept either graph before classification sets the assertions aside.
- Updated the ABox case study and slides in both languages.

## [0.66.0] - 2027-01-01

### Added
- The memoized tableau indexes universal restrictions and resumes nominal link searches at the first pending label. It also skips unchanged expansion scans and reuses blocking statuses on a fixed set of parentless nodes.
- Updated the architecture case study and slides in both languages.

## [0.65.0] - 2026-12-31

### Added
- For atomic inclusions A ⊑ ∃r.B with a single role, classification tries a compact
  graph that separates names by their base-32 digits. Only a successful check
  against the whole knowledge base lets it skip saturation and certificate generation.
- With inverse roles and atomic inclusions, two shared witnesses cover both directions.
  The EL certificate checker verifies the atomic derivations against the original axiom indices.

## [0.64.1] - 2026-12-31

### Fixed
- A blocking status refresh could copy the entire prefix of the status array
  once per node. Compute just the next entry and index dead and root nodes
  once when every status must be recomputed.

## [0.64.0] - 2026-12-30

### Added
- A checked certificate rule combines an existential and a universal restriction
  on the same source and role. The proof uses the existing existential witness.
- Hybrid classification can refine a witness with the named fillers required by
  universal restrictions at its source. On ORE 12012 a checked model reduced
  classification from a 200 s timeout to 24.600 s, matching HermiT.

### Regression checks
- At up to 10,000 axioms EL passed 165 in both versions and DL passed 145 then 144.
  On 10908 the four-way batch took 141.6 s then timed out at 180 s. In reverse
  order alone, v0.63.0 took 182.6 s and v0.64.0 took 142.8 s.
  Both passed. With roughly 40 s variation per binary and the cutoff
  crossing reversed, we count no reproducible loss. The [summary](docs/summary/2026-12-30-universal-witnesses.md)
  also accounts for the earlier v0.63.0 baseline of 146.

## [0.63.0] - 2026-12-30

### Added
- Hybrid classification can share a witness for demands at a single source under
  a globally functional role, including demands on subroles. The whole TBox
  must accept the graph. The existing certificate and tableau remain available.
- Four of six selected Horn timeouts completed at 200 s. The answers for
  11623, 1016 and 16669 matched HermiT. For 786 HermiT produced no reference
  answer within 900 s, so that result remains unchecked. The two inputs with
  inverse roles, 11629 and 9855, still timed out.

## [0.62.0] - 2026-12-29

### Added
- Hybrid classification for DL TBoxes. The EL model builder follows inverse edges, and
  can retry without contexts that violate functional restrictions. Only a graph checked
  against the whole TBox can settle a test. Tracing reports failed inclusions and chains.
- A proved shortcut for local upper bounds when a role has at most one distinct target.

- On 198 selected DL ontologies, completions rose from 116 to 132 with no losses.
  The 116 common cases took 2367.05 s before and 990.77 s after. All 16 new
  answers matched HermiT, including ore_ont_2121 on a longer reference run.

## [0.61.1] - 2026-12-29

### Fixed
- The local model checker uses label sets for class membership. This resolves the last of
  the 52 EL timeouts on ORE 2015, a hierarchy with one node carrying 123,311 labels.
- Role inclusions can be checked once per distinct edge role. Existentials and role chains
  look up successors by role. The consistency trace now marks the start of model checking.
- ORE EL through 10,000 axioms passed 164/165 then 163/165 in the loaded batch.
  The difference, ore_ont_13621, is at the 180 s deadline. Running alone, both versions
  passed in 169.09 and 169.79 s respectively, so we count no loss. User CPU time rose
  8.7% (117.79 to 127.98 s). The cause is uninvestigated. See the
  [paired results](docs/summary/2026-12-29-el-local-checks.md).

## [0.61.0] - 2026-12-28

### Changed
- The size of group satisfiability tests is probed between 4 and 32 instead of growing to 32.
- The chain rule keeps one path per end point and builds the neighbors once per node; same steps.

### Results
- The 119 large DL timeouts of v0.52.0, at 200 s beside v0.59.2: 19 to 21 classify, none lost,
  546 s to 452 s over those both solve. DL up to 10,000 axioms: the same 119 pass, time within 2 %.
  See `docs/summary/2026-12-28-dl-large-second-cycle.md`.

## [0.60.0] - 2026-12-28

### Added
- Nominal merging in the EL model: when the saturation finds a nominal name {m} among the subsumers of
  x, S(x) and S(m) are kept equal, and x gets the node of m (`EL.State.nomIn`, `State.mem`). Unproved;
  the checker refuses the model when the merge does not follow (x empty).

### Fixed
- `holdsAtL` and `gciAtRow` evaluate {a} ⊑ {b} by comparing the nodes from the hash map of nominals;
  before, the node of b was found by a search in the list of nominals. `holdsAtL_eq` covers the case.

### Results
- The 52 EL timeouts of the full track at 180 s: 51 classify, none wrong (49 with v0.59.1), none
  lost. ORE 2015 up to 10,000 axioms beside v0.59.2: DL 153 against 152, EL 165 against 164, EL time
  halved. See `docs/note/implemented/2026-12-28-el-nominal-merging.md`.

## [0.59.2] - 2026-12-28

### Fixed
- The commit of v0.59.1 left `lakefile.toml` empty, so v0.59.1 does not build; it is restored, with
  the code of v0.59.1 unchanged.

## [0.59.1] - 2026-12-28

### Fixed
- The EL saturation copied the set of successors of a role on every new edge
  (`m.insert r ((m.getD r {}).insert y)` shares the set); `EL.addTo` takes it out of the map first,
  so it is updated in place. Quadratic before for a node with 10^5 edges of one role.

### Results
- Of the 15 EL timeouts of the full track left by v0.58.2, 12 classify at 180 s (5 with v0.59.0),
  none wrong: 49 of the 52. ORE 2015 up to 10,000 axioms beside v0.59.0: DL the same, EL one more.
  See `docs/note/implemented/2026-12-28-el-saturation-copies.md`.

## [0.59.0] - 2026-12-28

### Added
- ABox abstraction (`Dali/Abstract.lean`, unproved): a model of one individual per type, unfolded to
  all individuals and checked.
- A large ABox can be set aside also when the TBox has data ranges but no nominal, with models of the
  TBox that have no data value (`KB.not_sub_of_valueless`, proved).
- `DALI_ON=trace`: progress lines at the phase boundaries of classification.

### Changed
- Duplicate removal for nominals and absorbed items with a hash set, proved equal to the list version;
  `CG.init` no longer indexes a list per nominal.
- Subset blocking skips candidates by a 64-bit signature of their label; the search takes the same steps.

### Results
- The 119 DL timeouts above 10,000 axioms of the full track, at 200 s beside v0.58.2: 11 to 17
  classify, none lost, 774 s to 46 s over those both solve; the new answers equal HermiT's.
- ORE 2015 DL up to 10,000 axioms at 180 s: one more (105 to 106), none lost, same time. See
  `docs/summary/2026-12-28-dl-large-first-cycle.md`.

## [0.58.2] - 2026-12-28

### Fixed
- `ELCert.check` was quadratic in the number of axioms: `concl` looked up the axiom of each step in
  the list `EL.inclusions K`. The list is now made an array once per check; the proofs take the
  array with the fact that its entries are inclusions of K.

### Results
- ORE 2015 up to 10,000 axioms beside v0.58.1: the same answers, EL 4 % less time, DL the same. Of
  the 28 EL timeouts left by v0.58.1, 13 classify at 180 s, none wrong: 37 of the 52 of the full
  track. See `docs/note/implemented/2026-12-28-linear-cert-check.md`.

## [0.58.1] - 2026-12-28

### Fixed
- `Graph.checkLocal` was slow on knowledge bases with many assertions: it now checks the assertions
  through `assertsRef`, which finds the node of a nominal in a hash map, and an ∃ through the backward
  rows only when the node has an incoming edge of the role (`bwdRoles`, `exRowB`, `holdsRowB`, with
  their proofs). The model check of ore_ont_14216 goes from 148 s to 51 s.

### Results
- ORE 2015 up to 10,000 axioms beside v0.58.0: EL the same, 3 % less time; DL 152 against 153 (one
  ontology at the time limit). Of the 39 EL timeouts left by v0.58.0, 11 classify at 180 s, none wrong:
  24 of the 52 of the full track. See `docs/note/implemented/2026-12-28-fast-model-check.md`.

## [0.58.0] - 2026-12-28

### Added
- The EL model of `Dali/EL.lean` takes nominals (each a context and a node of its own) and
  inclusions C ⊑ ¬D (saturated as C ⊓ D ⊑ ⊥). Unproved; the checker refuses the model when a nominal
  would need a second node.
- `classify` takes the consistency of a knowledge base with assertions from its checked EL model.

### Fixed
- `Graph.checkLocal` checked an assertion {a} ⊑ C at every node; it now checks it at the node of a
  (`candNodes`, `mem_candNodes`).

### Results
- ORE 2015 up to 10,000 axioms beside v0.57.0: same answers, EL 10 % less time, DL the same. Of the
  52 EL timeouts of the full track, 13 classify at 180 s (7 with v0.57.0), none wrong.
  See `docs/note/implemented/2026-12-27-el-model-nominals.md`.

## [0.57.0] - 2026-12-27

### Added
- `Dali/ELCert.lean`: certificates for EL subsumptions, a checker and its soundness theorem
  `ELCert.check_sound` (rules for ⊓, ∃, role inclusions, chains of two roles, transitive roles, ⊥ and
  disjointness).
- `Dali/ELBuild.lean`: an unproved saturation on concepts that writes the certificates.
- `classifyCore` takes unsatisfiable names and subsumptions from the checked certificate, with their
  proofs, before any tableau test (`Stats.cert`).
- `scripts/ore-horn.py`: counts the non-Horn inclusions of ORE ontologies.

### Results
- ORE 2015 up to 10,000 axioms, 300 s, beside v0.56.0: EL 164 to 165 (all), 9.6 % less time; DL 151
  to 152 (ore_ont_7216 in 7 s). ore_ont_6198: 300 s to 6 s. The 52 EL timeouts of the full track
  (v0.52.0) at 180 s: 7 classify, the largest with 113,623 axioms in 50 s, none wrong. See
  `docs/note/implemented/2026-12-27-el-certificates.md` and `docs/summary/2026-12-27-horn-count.md`.

## [0.56.0] - 2026-12-27

### Changed
- `searchLearn` takes the step before it looks up learned conflicts, and with memory on confirms
  their facts in the label hash sets of the search state (`FState.pre`); `runLearn` and the searches
  from the pre-model pass them. Refutations are checked at the end as before.
- The ∀r.C/∃r.D clash test takes the ∃ of a label and their negations once per node.

### Results
- ORE 2015 up to 10,000 axioms, 300 s, beside v0.55.0: DL 150 to 151 (ore_ont_9540 in about 250 s),
  every other result the same; 0.6 % less time over DL and 1.8 % over EL. See
  `docs/note/implemented/2026-12-27-learned-conflicts-from-label-sets.md`.

## [0.55.0] - 2026-12-27

### Changed
- `newPrefix`: the entries a step put in front of a list, found in compiled code by walking to the
  old list in memory instead of comparing lengths. `CG.delta` and `FState.refresh` use it.
- Whether a nominal is at two nodes is read from the nominal index instead of all facts.

### Results
- ORE 2015 up to 10,000 axioms, 300 s, beside v0.54.0: the same result for every ontology, 3.0 % less
  time over DL, 2.2 % over EL; ore_ont_960 102 s to 99 s. See
  `docs/note/implemented/2026-12-27-new-entries-without-counting.md`.

## [0.54.0] - 2026-12-27

### Changed
- The indexes of the nominal and value merge rules (`FState.nomAt`, `FState.valAt`) live in the search
  state and are updated with each new fact, instead of being rebuilt from all labels at every step;
  data values are keyed by a hash of their fields (`Value.hashKey`) instead of their printed form.
  The rules pick the same pair; the kernel proofs keep the list versions.

### Results
- ore_ont_960 beside v0.53.0: 123 s to 103 s (two runs each), byte-equal output.
- ORE 2015 up to 10,000 axioms, 300 s, beside v0.53.0: the same result for every ontology (DL 150,
  EL 164), 15.6 % less time over DL, 1.1 % over EL. See `docs/summary/2026-12-27-finder-cost.md`.

## [0.53.0] - 2026-12-27

### Changed
- The rule finder keeps the label of every node as a hash set next to its view (`FState.labS`),
  updated with each new fact; label membership in the finder, `trueIn` and `falseIn` goes through it.
  Without memoization (kernel proofs) the lists are used.
- The local deterministic rules (⊓, lazy unfolding, Self, domains of ∃ and ≥) start at a cursor per
  node (`FState.locC`): the concepts before it have nothing left to do until the next merge. The same
  action is found, so the search makes the same steps.

### Results
- ore_ont_5502: 202 s to 151 s with the cursor, 93 s with both, byte-equal output; ore_ont_960
  unchanged.
- ORE 2015 up to 10,000 axioms, 300 s, beside v0.52.0: DL 147 to 150 (ore_ont_10908, 15968, 7775),
  none lost; EL 164 both, 14.5 % less time. See `docs/summary/2026-12-27-finder-cost.md`.

## [0.52.0] - 2026-12-27

### Changed
- The rule that merges two nodes standing for the same data value finds the candidates in one pass
  over the labels (keyed by the printed value) instead of scanning all nodes for every value of every
  node at every step. It picks the same pair; the kernel proofs keep the list version.

### Results
- ore_ont_960, beside v0.51.0: whole run 160 s to 119 s, byte-equal output.
- ORE 2015 up to 10,000 axioms, 300 s, beside v0.51.0: DL 138 to 148 passed (ore_ont_10594, 10781,
  14896, 3050, 3795, 4834, 5943, 6060, 7025, 7320), none lost, 11 % less time over the 138 both finish;
  EL 164 as before. See `docs/summary/2026-12-27-finder-cost.md`.

## [0.51.0] - 2026-12-27

### Changed
- The rule finder collects the live nodes of each nominal in one pass over the labels when it looks for
  two nodes to merge, instead of comparing every pair of nodes for every nominal at every step. It
  picks the same pair, so the search and its output are unchanged. Proofs that run the reasoner in the
  kernel keep the list version.

### Results
- ore_ont_960, beside v0.50.0 on the same server: first-model search 41.9 s to 34.0 s, whole run
  167 s to 160 s, byte-equal output.
- ORE 2015 up to 10,000 axioms, 300 s, beside v0.50.0: the same result for every ontology (EL 164,
  DL 138 passed); 2.5 % less time over the DL ontologies both finish. See
  `docs/summary/2026-12-27-finder-cost.md`.

## [0.50.0] - 2026-12-26

### Changed
- Classification keeps only the superclasses that hold (`Hier.sup`, read through `Hier.has` and
  `Hier.supers`) and lists the candidates that remain, instead of n × n tables; its loops and the
  output visit only those.

### Results
- ore_ont_14934 (34,600 classes): more than 12 GB before, 177 MB and 11 s now, the same pairs as ELK.
- Against v0.49.0, ORE 2015 up to 10,000 axioms, 180 s: 298 finished by both with identical output,
  none lost. See `docs/summary/2026-12-26-sparse-hierarchy.md`.

## [0.49.0] - 2026-12-26

### Added
- One saturation model for EL knowledge bases (`Dali/EL.lean`, unproved). The classifier gives the
  canonical model to the checker before the satisfiability tests; if it passes, it refutes every
  subsumption that does not hold.
- `Dali/Local.lean`: a proved check of a graph that looks at an inclusion only at the nodes that can
  be in its left side (`checkLocal_sound`).

### Changed
- Checking large graphs: adjacency rows built in one pass, long rows hashed, role chains through
  successor tables, each proved equal to the old definition.

### Results
- Against v0.48.0, ORE 2015 up to 10,000 axioms, 180 s: 290 finished by both with identical output,
  7 more classified (all agree with ELK or HermiT), none lost; the common ones 1,715 s to 1,425 s. See
  `docs/summary/2026-12-26-el-saturation.md`.
- Axioms of the theorems: `propext`, `Classical.choice`, `Quot.sound`.

## [0.48.0] - 2026-12-26

### Added
- Group satisfiability tests. Classification tests several untested names in one search: one new
  node per name, in the pre-model (`CG.shiftBy`) or in the graph of a test of the top concept
  (`satGroupFrom`). If `CModel.ofI?` checks the result, every name in its labels is satisfiable, as
  with any checked model; a group whose search or check fails is split in two, down to single names.
  No new proof is needed.
- Whether groups pay depends on the cost of a single test. The loop times single tests and groups in
  compiled code (`timed`; the kernel sees 0), keeps a group of k names when its time per settled name is
  under half the mean single test, then doubles k up to 32, and otherwise halves k and waits longer
  before the next try. The statistics line counts the groups.

### Changed
- `transStep` follows role chains through the adjacency rows on graphs of 30 nodes or more, as for
  transitive roles; group graphs have hundreds of nodes.

### Results
- Measured side by side with v0.47.0 on the same server (300 s, 3 in parallel each, other jobs running):
  ORE 2015 up to 10,000 axioms, EL 158 and 158, DL 130 and 138. Newly classified: ore_ont_960, 148,
  1790, 6765, 7474, 8322, 8999, 9668 (modules of SWEET, 190 to 275 s) and 14194; lost 16303, which took
  275 s with v0.47.0. No different answer. On the ontologies both classify, EL 701 s to 567 s, DL
  1,117 s to 1,003 s; ore_ont_10742 159 s to 22 s, 13113 147 s to 3 s, 13035 59 s to 4 s. Slower:
  ore_ont_3349 151 s to 287 s, 541 70 s to 118 s, 10702 37 s to 62 s, 8641 43 s to 66 s.
- Random-test counts and every conformance suite as before. Axioms of the theorems: `propext`,
  `Classical.choice`, `Quot.sound`. See `docs/summary/2026-12-26-group-satisfiability-tests.md`.

## [0.47.0] - 2026-12-26

### Changed
- Role checks over neighbors. `transStep`, which closes a model under transitive roles before it is
  checked, visited every triple of nodes; on graphs of 30 nodes or more it now visits only the nodes in
  each node's adjacency row, built once per step, sorted and without duplicates. The checker's test of
  inverse roles visits the row of each node (`allNear`, as for role inclusions); `allNear_eq_mem` and
  `related_adj_mem` keep `indexedCheckW_eq`.
- Adjacency rows take the closure of each role under role inclusions from a hash map built once per
  table (`upMemo`, `@[csimp] adjacency_eq_fast`), and data atoms read node values from a table
  (`valTable`, `@[csimp] valTable_eq_fast`). The kernel keeps the plain definitions.

### Results
- ore_ont_960 (SWEET) alone: the same 2,078 tests, 4,150 s with v0.44.0, 1,214 s with v0.47.0 (3.4 times faster), byte-equal output.
- ORE 2015 up to 10,000 axioms, on a 128-core server at low load (300 s, 3 in parallel), v0.44.0 and
  v0.47.0 on the same machine: EL 158 and 158, DL 129 and 130 (+16303). No different answer. On the
  ontologies both classify, EL 738 s to 661 s, DL 1,092 s to 1,029 s; ore_ont_10742 178 s to 153 s.
- Random-test counts and every conformance suite as before. Axioms of the theorems: `propext`,
  `Classical.choice`, `Quot.sound`. See `docs/summary/2026-12-26-neighbor-only-role-checks.md`.

## [0.46.0] - 2026-12-26

### Changed
- `KB.define`, which turns pairs of inclusions into definitions before classification, no longer scans
  all axioms once per candidate. The choice of definitions is a hash-indexed version outside the proofs
  (`implemented_by`); the two filters are one function, proved equal to an indexed one (`split_eq_fast`,
  `@[csimp]`). Its time falls from 3.04 s to 0.01 s on ore_ont_8864 and from 1.31 s to 0.01 s on
  ore_ont_2129. Output is byte-equal on the 286 ORE 2015 ontologies of up to 10,000 axioms that both
  versions classify within 180 s; small ontologies spend little time there, so the total barely changes.
  Axioms of the theorems: `propext`, `Classical.choice`, `Quot.sound`.

## [0.45.0] - 2026-12-26

### Changed
- The checker's filter of relevant axioms and the repair of defined names no longer scan every axiom
  of the knowledge base for every graph. `Dali/Index.lean` groups the axioms once, in `KB.prep`, by a name
  their left side needs (`guardOf`: for A, A ⊓ B, ∃r.A the name A); a graph reads only the groups of the
  names that label one of its nodes. `Graph.checkIdx` is `Graph.check` on the axioms found that way, and
  `checkIdx_sound` proves that a true answer is a true answer of `Graph.check` (the index covers every axiom
  a graph can make relevant, `RelIdx.gciCover` and `defCover`), so `check_sound` still vouches for the
  models. `Graph.verdictI` and `CModel.ofI?` use it. `fixDefsI` repairs defined names with the definitions the
  same index finds, in their original order, so the graphs are the same as before; it is outside the checker.
  Axioms of the new theorems: `propext`, `Classical.choice`, `Quot.sound`. Over 14 ORE ontologies, user CPU
  85.2 s to 69.1 s (EL 8864 15.8 s to 7.3 s, EL 2129 6.4 s to 3.7 s, EL 9612 6.1 s to 3.8 s); answers identical and `dalitest`
  prints the same counts. DL 6817 is 18 percent slower (6.0 s to 7.1 s), an effect of any extra live data
  in the prepared knowledge base: an unrelated field of the same size does the same. See
  `docs/2026-12-25-profile-ore.md`.

## [0.44.0] - 2026-12-26

### Changed
- Checker: an assertion {a} ⊑ C is evaluated at the node of a through the adjacency rows (`holdsRow`):
  ∃, ∀ and self visit the row of the node instead of every edge for every node, and ∃r.{b} is one lookup in
  the row. `holdsRow_eq` proves it equal to `holds`, and `@[csimp] assertsRef_eq_assertsFast` keeps
  kernel `decide` on the plain definition. In ore_ont_960 the old evaluation was 21 % of the time.

### Results
- ore_ont_1481 65 s to 59 s (43 s in the ORE run), ore_ont_2453 20 s to 17 s.
- ORE 2015 up to 10,000 axioms (300 s, 3 in parallel, under load): EL 158 (v0.42.0: 156, +10742, +3349),
  DL 127: ore_ont_10908 timed out, but alone it takes 278 s against 286 s with v0.42.0. No different
  answer. On the ontologies both versions classify, EL 1,139 s to 755 s, DL 1,337 s to 1,410 s (load).
  Random-test counts and every conformance suite as before. See
  `docs/summary/2026-12-26-assertions-through-rows.md`.

## [0.43.0] - 2026-12-26

### Changed
- Classification: the candidate superclasses of a name (`cand`) are rows of type `CRow`: not tested, all
  names, or the names still possible, as a list and a byte table. `refine` used to walk a whole row of `n`
  entries for every node of every model and every name true there; a row that has been refined once now
  visits only its remaining entries, which are few. Answers are the same by construction: the entries
  cleared are the same. Over 14 ORE ontologies, user CPU 90.5 s to 82.8 s (EL 1493 5.4 s to 3.4 s, DL
  15944 4.5 s to 3.5 s); outputs identical and `dalitest` prints the same counts. See
  `docs/2026-12-25-profile-ore.md`.

## [0.42.0] - 2026-12-26

### Changed
- Classification: when the TBox has nominals (the pre-model is in use), each test is first run on the
  class axioms alone. An unsatisfiable answer there holds in K, since every model of K is a model of
  fewer axioms (`KB.unsat_of_gcis` in `Dali/Split.lean`); a model there is dropped and the test goes on
  to the pre-model and then to a search from scratch. `owlbench` reports the count `from the TBox`.
- Checker: atom tables test membership in a `Std.HashSet` per node, built once per check, instead of
  `List.contains` on the label. `extensionW` and `indexedCheckW` are parametric in the sets;
  `indexedCheckW_eq` and `@[csimp] indexedCheck_eq_fast` keep kernel `decide` on the lists.

### Results
- ore_ont_1481: 139 s to 65–75 s (802 of 951 tests from the TBox, 149 from the pre-model, none from
  scratch); ore_ont_13035 159 s to 127 s; ore_ont_2453 24.8 s to 17–20 s. Single runs under load.
- ORE 2015 up to 10,000 axioms (300 s, 3 in parallel), measured with the TBox step: EL 156 (v0.41.0:
  154, +6566, +8641) and DL 128 (+13113), no different answer, none lost; on the ontologies both
  versions classify 1,339 s to 869 s (EL) and 1,955 s to 1,689 s (DL). Random-test counts as before.
  See `docs/summary/2026-12-26-tbox-alone-proofs.md`.

## [0.41.0] - 2026-12-25

### Changed
- Readers (`scripts/owl.py`, `scripts/functional.py`): `DifferentIndividuals` and `owl:AllDifferent` with
  16 members or more, none repeated, are no longer n² pairs {a} ⊑ ¬{b}. Member i gets the binary digits
  of i on fresh names (`distinct`): bit j as {a} ⊑ B_j or {a} ⊑ ¬B_j, n log n axioms. Two members with
  the same element would need a digit both ways, and any model of the rest with different members
  becomes a model by reading B_j as the members whose digit j is 1, so the answers about the other names
  are the same. The fresh names have spaces; `scripts/ore.py` does not classify them.
  `tests/test_distinct.py`.

### Results
- ore_ont_1481 (1,063 individuals): 267,925 premises to 9,140, a timeout at 600 s to 139 s, the same
  hierarchy as ELK. ORE 2015 up to 10,000 axioms (300 s): EL 154 (v0.38.0: 153) and DL 127, no
  different answer, none lost; measured with the v0.38.0 binary, since only the readers change. KRSS,
  DIG, Liebig, WebOnt, modularity, misc and OWL 2 RDF/XML as before. See
  `docs/summary/2026-12-25-distinct-binary-digits.md`.

## [0.40.0] - 2026-12-25

### Added
- `scripts/dali.py`: ask about an ontology file from the command line (`check`, `classify`, `sat`,
  `sub`, `type`), in English or Chinese, with the counter-model or example model printed.
- `scripts/tour.py`: a guided tour of ten lessons with the ontologies in `examples/tour/`, in English
  and Chinese; `--markdown` writes `docs/tutorial.md` and `docs/tutorial.zh.md`. `tests/test_tour.py`
  checks every answer the tour announces.
- `daliowl` prints the checked model on a second line when its input has `"show": true`. Display only.

### Changed
- README: quick start and command line first; outdated roadmap and per-stage result tables replaced.

## [0.39.0] - 2026-12-25

### Changed
- The search removed duplicates from the neighbor list of a node (`nbrs`), from the inequalities of a node and
  from the dependency lists with `List.eraseDups`, which is quadratic. Once a list has 16 entries or more it
  now takes one pass with a hash set (`dedupNatSet`). `dedupNatRef_eq_dedupNatSet` proves it equal to
  `eraseDups` (same entries, same order), and `@[csimp]` makes only the compiled code use the set, because
  the kernel cannot reduce hash sets. Axioms: `propext`, `Classical.choice`, `Quot.sound`. EL 13578: 9.0 s to
  5.7 s; answers identical on 14 ORE ontologies and `dalitest` prints the same counts. See
  `docs/2026-12-25-profile-ore.md`.

## [0.38.0] - 2026-12-25

### Added
- Search: `nomLink`, an action that adds the edge i r j when ∃r.{o} is on i and {o} on j, instead
  of a new successor merged into j (a merge rebuilds the view of the search). `exec_sound` proves
  it from `NomOK`.
- Classification: pre-model reuse (roadmap 1.5, item 2b). When the TBox has at least 16 nominals
  and the ABox cannot be set aside, each satisfiability and subsumption test first searches from
  the graph of the consistency check, with the tested concept at a fresh node. Only a model that
  `Graph.check` accepts is used; otherwise the test runs from scratch as before.

### Changed
- Model checker: an assertion {a} ⊑ C is evaluated at the node of a only, ∃r.{b} there by one edge
  test. Compiled code finds the node of a nominal in a hash map; the kernel sees the list lookup
  (`@[csimp] assertsRef_eq_assertsFast`). `check_eq` and `check_sound` are proved as before;
  axioms `propext`, `Classical.choice`, `Quot.sound`.

### Results
- ore_ont_2453 (38,475 premises, 415 individuals): a timeout at 180 s before, 21 s now, 108 of 143
  tests answered from the pre-model.
- ORE 2015 up to 10,000 axioms (300 s): EL 153 and DL 127 of 165 (v0.35.0: 150 and 116), no
  different answer and no ontology lost; with v0.36.0 included. The random tests print the same
  counts; DL'98, DIG, KRSS, Liebig, WebOnt, OWL 2 RDF/XML and misc as before. See
  `docs/summary/2026-12-25-premodel-reuse.md`.

## [0.37.0] - 2026-12-25

### Changed
- `CG.nomTwice` looked into its table after inserting into it, so the table was shared at every insertion and
  copied each time (quadratic in the number of nominal facts). It now looks first and then inserts. The result is
  the same. DL 6817: 15.9 s to 6.6 s; EL 3313: 6.7 s to 3.6 s (with v0.36.0). Answers are identical on 14 ORE
  ontologies and `dalitest` prints the same counts. See `docs/2026-12-25-profile-ore.md`.

## [0.36.0] - 2026-12-25

### Changed
- The indexed model checker tests role inclusions and transitivity through the adjacency row of each
  node (`allNear`) when the row is shorter than the graph, instead of trying every pair of nodes.
  Otherwise it takes the former path, so graphs with few nodes and many edges (DL 13762) do not slow
  down. `all_range_nbrs` and `allNear_eq` prove both paths equal to the former test, and
  `indexedCheck_eq` is proved as before; `check_sound` is unchanged. Axioms: `propext`,
  `Classical.choice`, `Quot.sound`. Answers are identical on 14 ORE ontologies and `dalitest` prints
  the same counts. DL 6817: 23.5 s to 15.9 s (one run at a time); the other profiled ontologies are unchanged.
  See `docs/2026-12-25-profile-ore.md`.

## [0.35.1] - 2026-12-25

### Fixed
- `scripts/ore.py run` stopped the whole run when one ontology was killed by the memory limit;
  such ontologies are now recorded as `memout` (other crashes as `error`) and the run goes on.

### Results
- ORE 2015 competition protocol (all 298 EL and 306 pure_dl ontologies, 180 s, 10 GB): Dali
  solves 184 EL and 89 DL ontologies with no different answer; HermiT on the same machine 272 and
  248, ELK 298. See `docs/2026-12-25-performance-comparison.md`.

## [0.35.0] - 2026-12-25

### Changed
- Search (∃ rule): ∃r.C needs no new successor when an r-neighbor has a label where C is true by
  the propositional rules alone (`trueIn`), for example a neighbor with A for ∃r.(A ⊔ B). Before, only
  a neighbor with C itself in its label counted, and with inverse roles the tree kept growing: in a
  39-axiom core of ore_ont_541 (role inclusions with inverses) the graph reached 1,933 nodes and
  4,121 branches. The model check vouches for the result, as for every step of the search.
- Readers (`scripts/owl.py`, `scripts/functional.py`): `drop_trivial_top` drops r ⊑
  owl:topObjectProperty and chains into it, which hold in every interpretation, and the
  inverse declaration of the top property when nothing else mentions it. The universal role then
  no longer brings in its anchor nominal (⊤ ⊑ ∃U.{anchor}). The result is a conservative extension
  of what is left, so every answer about the remaining names is the same.

### Results
- ore_ont_541: satisfiability of biotoplite#Action, a timeout before, takes 0.13 s; its 39-axiom core
  6.6 s to 0.12 s (12 nodes). The whole classification still times out: other names have large
  pairwise-blocked graphs (see `docs/2026-12-24-roadmap.md`, item 1.5, cause 3).
- ore_ont_13762: about 180 s to 54 s against v0.29.0 with the reader change; the same hierarchy.
- DL'98 bike3: 38.8 to 37.6 billion instructions against v0.34.0. The random tests print the same
  counts; WebOnt, OWL 2 (RDF/XML), DL'98, DIG, KRSS, Liebig, modularity and misc as in v0.34.0;
  ORE EL 150 and DL 116 (v0.29.0: 112) of 165 ontologies up to 10,000 axioms, no different answer.

## [0.34.0] - 2026-12-25

### Changed
- `extensionB` evaluates ∃ and ∀ by walking the adjacency row of a node once (`exRow`, `allRow`,
  `exRow_eq`, `allRow_eq`) instead of calling `related` for each neighbor, which scanned the row
  again (degree squared per node). It takes the adjacency table in place of `adj` and `nbrs`;
  `extensionB_eq` is proved for the new form. `check_sound` is unchanged.

### Results
- ore_ont_13762 (DL) 86.7 s to 49.1 s against v0.33.0; the other profile tasks unchanged.
  Same answers; the random tests print the same counts.

## [0.33.0] - 2026-12-25

### Changed
- `classifyCore`, satisfiability phase: a name is known satisfiable from the models found so far when
  it labels a node of one of them; the atoms that label some node are kept in a hash set instead of
  searching every node of every model for each name. Same answers and certificates.

### Results
- ORE 2015 profile tasks, user CPU time against v0.32.1: ore_ont_1493 7.0 s to 5.5 s, ore_ont_9612
  9.9 s to 7.6 s, ore_ont_15944 6.2 s to 4.7 s. See `docs/2026-12-25-profile-ore.md`, step 4.

## [0.32.1] - 2026-12-25

### Fixed
- v0.32.0 used the hash set of labels only for graphs of 8 or more nodes, so most of the
  classification checks still scanned the labels per axiom. The compiled code now uses it for every
  size: `@[csimp] relevantRef_eq_relevantSet` (the kernel keeps the plain definition for `decide`
  proofs). The speedups reported for v0.32.0 were measured on this form. ore_ont_1493 13.2 s to 7.1 s
  against v0.32.0.

## [0.32.0] - 2026-12-25

### Changed
- `Graph.relevant` collects the labels of a graph of 8 or more nodes in a hash set once
  (`labelSet`, `mayHoldS`, `mayHoldS_eq`) instead of scanning every label for every axiom; smaller
  graphs kept the plain definition (`relevantRef`, `relevant_eq`); see 0.32.1. `fixDefs` shares the set. `check_sound` is unchanged; its axioms are still
  `propext`, `Classical.choice`, `Quot.sound`.

### Results
- ORE 2015 profile tasks, user CPU time: ore_ont_1493 13.5 s to 7.1 s, ore_ont_15944 11.6 s to 6.2 s,
  ore_ont_9612 14.8 s to 9.9 s. Same answers; the random tests print the same counts. See
  `docs/2026-12-25-profile-ore.md`, step 3.

## [0.31.0] - 2026-12-25

### Changed
- `refine` (classification): the names true at a node are read off its labels through `nameIndex`
  instead of evaluating every name at every node, and candidate rows are cleared in place.
  Same answers.

### Results
- ORE 2015 profile tasks, user CPU time: ore_ont_1493 16.6 s to 13.4 s, ore_ont_9612 17.7 s to
  14.5 s, ore_ont_4655 6.4 s to 4.6 s. See `docs/2026-12-25-profile-ore.md`, step 2.

## [0.30.0] - 2026-12-25

First profile-driven optimization (`docs/2026-12-25-profile-ore.md`: where the time goes on ORE 2015).

### Changed
- `daliowl` renames the vocabulary of a classification problem to short names `n0`, `n1`, … with one
  shared object per name, so equal names compare by pointer; the answer is printed with the original
  names. Identical answers on all profiled ontologies.
- `extensionB`, nominal case: `nomOf` (a linear association-list lookup) is evaluated once per
  concept, not once per node. `extensionB_eq` is unchanged.

### Added
- `docs/2026-12-25-profile-ore.md`: a perf profile of 14 ORE 2015 classification tasks and the
  first round of fixes.

### Results
- Same answers on 14 profiled ontologies; the random tests print the same counts. User CPU time:
  ore_ont_8744 (DL) 57 s to 3.3 s, ore_ont_6817 (DL) 125 s to 29 s, ore_ont_3313 (EL) 31 s to 12 s;
  most others a few percent to 25% faster.

## [0.29.0] - 2026-12-25

Fewer tests in classification and cheaper model checks, both certified as before.

### Changed
- `classifyCore` takes the rows high in the hierarchy first, and in a row the most specific
  candidates first; a proved a ⊑ b adds b's known superclasses to a without tests. ore_ont_11316:
  75 subsumption tests instead of 8,576.
- `Graph.check` skips inclusions whose left side holds at no node and definitions whose sides hold
  at no node (`mayHold`, `holds_of_mayHold`, `referenceCheck_relevant`; `check_sound` unchanged).
- The indexed checker evaluates ∃ and ∀ over the neighbors in the adjacency table (`nbrs`,
  `mem_nbrs`; `extensionB_eq` proved for the new form). `fixDefs` skips definitions that hold nowhere.
- `daliowl` prints classification statistics on standard error.
- `scripts/ore.py`: timed reference runs (`--rerun`), `--tag` for log names.

### Added
- `docs/2026-12-25-benchmark-survey.md`: OWL reasoner competitions, benchmarks and evaluation
  reports from ORE 2012 to 2026, and which of their numbers are comparable.

### Results
- ORE 2015 up to 10,000 axioms: EL 150 of 165 as ELK (147), DL 112 of 165 as HermiT (110); no
  different answer. Ontologies classified by both versions: 1,059 s instead of 3,015 s (EL), 2,270 s
  instead of 3,157 s (DL). ore_ont_2129: 27 s instead of 130 s.
- All other suites and the random-test counts unchanged.

## [0.28.0] - 2026-12-25

Real ontologies: the ORE 2015 classification tracks, and the ABox set aside with a proof.

### Added
- `daliowl` classifies when the input has `classify` (a list of class names): `sub`, `unsat` and
  `unknown` lines, or `inconsistent`.
- `scripts/ore.py` runs the ORE 2015 corpus (`scripts/fetch-ore2015.sh`; Zenodo 18578, not vendored)
  and compares with HermiT or ELK (`scripts/Reference.java`, OWL API from ROBOT's jar).
- `Dali/Split.lean`: in a consistent KB whose TBox and definitions have no nominal and no data range,
  a counter-model from the TBox refutes in the KB (`KB.not_sub_of_split`, `KB.sat_of_split`), by the
  disjoint union of two models and a lemma on embeddings closed under role successors.
- `tests/test_ore.py`.

### Changed
- `classify` checks consistency once and then classifies against the TBox alone when the split
  applies. ore_ont_11316: 15 s instead of 48 s; ore_ont_11577: 1.2 s instead of a timeout.
- A satisfiable name or a refuted pair whose model fails the check is now reported as unknown
  instead of being dropped silently (it did not happen in any run).

### Results
- ORE 2015, up to 10,000 axioms, 300 s: EL track 147 of 165 with the same hierarchy as ELK (v0.27.0:
  144), DL track 110 of 165 as HermiT (101); no different answer; the rest are timeouts, 4
  unsupported inputs and 1 partial.
- All other suites unchanged.

## [0.27.0] - 2026-12-24

Large numbers in consistency checks: checked models instead of "unknown", and one test error.

### Added
- A KB with a number above the expansion budget (255) still gets one search that does not expand
  such numbers. A model it finds is now accepted, since the model checker vouches for it; before,
  only a refutation was.
- At-least restrictions whose successors are data values (∀r.D with a data range D) are expanded
  up to 4,097, the number of values `refute` enumerates, instead of 255.
- `docs/2026-12-24-roadmap.md` (the ordered plan) and `docs/2026-12-24-work-report.md`.

### Changed
- `greedyNeq` keeps only the inequalities among the nodes it looks at, in a table sized once:
  I5.8-002 (256 values) takes 8 s instead of 24 s.

### Fixed
- WebOnt description-logic 909 expects an inconsistency, but the ontology has a one-element model.
  The runners report it as an erratum after confirming the model (`tests/known-errata.md`).

### Results
- WebOnt reasoning: 182 pass (181), 0 wrong, 5 unknown (7), 1 erratum (909). miscellaneous-010, the
  other erratum, needs about 115 s against a 120 s limit (114 s in v0.24.0) and timed out this time.
- W3C OWL 2 Extracredit: 21 pass, 1 erratum (909), 5 unknown, 4 timeouts (662 to 664 and
  miscellaneous-011, close to 15 s). Approved: 348 pass and the two wine consistency checks timed
  out in the parallel regression run, as in v0.26.0.
- I5.8-002 (256 bytes): consistent with a checked model.
- Stage 4, DL'98, random tests: unchanged.

## [0.26.0] - 2026-12-24

The rest of the OWL 2 datatype map, and counting data values without making successors.

### Added
- `Dali/Regex.lean`: regular expressions over code points, matched by derivatives. `Re.isEmpty`
  proves that an expression matches nothing (`isEmpty_sound`).
- Data atom `pat`: a pattern on the characters or on the language tag of a text. `refute` decides
  sets of patterns with `Re.isEmpty`; `candidates` finds strings for them.
- `clashFew`: ≥n r.C with data literals that fewer than n values satisfy is a clash, proved by the
  pigeonhole principle (`allValues_mem`). KBs with cardinalities above 255 are searched once for
  such a clash instead of being answered "unknown" at once.
- `scripts/xsdregex.py`: XSD regular expressions, Unicode categories included.
- Datatypes xsd:normalizedString, token, language, Name, NCName, NMTOKEN, hexBinary, base64Binary
  and anyURI; facets xsd:length, minLength, maxLength, pattern and rdf:langRange; datatype definitions
  in both readers.

### Changed
- `greedyNeq` uses a hash set of the inequalities and stops early.
- `refute` sees that a time outside `time` and `zoned` does not exist, and `allValues` uses the
  tightest bounds.

- OWL 1 documents may contain a class expression outside any axiom (it asserts nothing).

### Results
- WebOnt reasoning: 181 pass (175 in v0.25.0), 0 wrong, no timeout. New: I5.8-001, 003, 004 and 005
  (counting data values), I5.26-010 and I5.5-005 (standalone expressions). Compared with v0.24.0, 20 tests moved
  from unsupported to decided, none in the other direction.
- W3C OWL 2 from RDF/XML: Approved 350/350, Extracredit 21 (15), no status 21/21 (20), Proposed 9/9.
- Stage 4, compared with v0.24.0 (the v0.25.0 README kept the v0.24.0 rows): modularity 6 (5),
  MechanicalEngineering being read since the annotated-axiom fix of v0.25.0; misc 21 unsupported (27),
  six files now decided: five in Turtle, datatypeDefinition.ttl among them, and ticket539.ofn.
  DL'98 unchanged.
- Random tests: the old counts are unchanged. New lines: "Pattern sets, 3000 cases: with a value
  1487, refuted 1513" and the fixed `clashFew` cases.

## [0.25.0] - 2026-12-24

All OWL 2 syntaxes: Turtle, N-Triples, OWL/XML and Manchester syntax, next to RDF/XML and functional
syntax.

### Added
- `scripts/turtle.py`: Turtle 1.1 and N-Triples reader and an N-Triples printer. It passes all W3C RDF
  1.1 Turtle and N-Triples tests (`scripts/fetch-rdf-tests.sh`, `scripts/rdftests.py`).
- `scripts/owlxml.py`, `scripts/manchester.py`: OWL/XML and Manchester readers and printers, into and
  from the parse tree of the functional-syntax reader.
- `scripts/syntax.py` recognizes the syntax of a document; the OWL 1, modularity and misc runners read
  all of them.
- `scripts/syntaxes.sh` and `scripts/Convert.java` render the OWL 2 test documents with the OWL API in
  four syntaxes; `scripts/stage5.py --syntax` runs the tests from any of them.
- Functional syntax: imports, anonymous individuals (also in conclusions), annotation axioms.
- RDF: annotations of annotations, axioms about anonymous inverse properties, reified axioms
  without the main triple.

### Changed
- IRIs are resolved by RFC 3986 instead of `urllib.parse.urljoin`.
- An ontology header in a conclusion claims nothing in OWL 2 and in the modularity tests; in the OWL 1
  tests it claims that the premises have one.
- WebOnt tests with datatypes in their manifest are run, unless they assume an unsupported datatype.

### Results
- OWL 2 from each of RDF/XML, Turtle, OWL/XML, Manchester and functional syntax, 15 s per task:
  Approved 350 of 350, Extracredit 15 of 31, no wrong answer.
- WebOnt: 175 pass, from 162. Misc: three more inputs read. Lean code, random counts and the demo
  are unchanged.

## [0.24.0] - 2026-12-22

Learning from conflicts. All 350 reasoning tasks of the approved OWL 2 tests pass.

### Added
- The search finds out which facts a conflict really used, remembers them, and closes every later
  branch that contains them. A conflict about a single node holds at every node. Learned conflicts
  are not trusted: each has a refutation, which is checked before the final one may refer to it.
- New checked steps: use a learned conflict, leave node numbers unused, apply a domain axiom because
  of ∃r.C before the successor exists, and close a node with ≥m r.C and ≤n r.C for n < m.
- `dalitest` compares the new blocking with the old one on random KBs without inverse roles.
  `dalijumptest` checks learned conflicts, true and forged.

### Changed
- ∃r.C and ∀r.¬C at one node are a conflict at once.
- ≥1 r.C becomes ∃r.C and ≤0 r.C becomes ∀r.¬C in the negation normal form.
- Two r-neighbors of a node with ≤1 r are merged before any disjunction is split.
- The nodes of individuals sleep until an edge joins them to the tested concept, or until nothing
  else is left to do.
- Without inverse roles and role chains, any earlier node with a larger label blocks a node.
- Large models are completed with the edge index of the model checker.
- The dependency labels and the late rebuilding of v0.22 are gone from the main search. The older
  search remains for proofs in the kernel and as a fallback.

### Results
- OWL 2 Approved: 350 of 350, from 347. New are `WebOnt-miscellaneous-001` and 002 (about 11 seconds)
  and `WebOnt-description-logic-661` (2 seconds). Extracredit: 15 of 31, from 14.
- Liebig: 31 of 31, from 29. The two new ones take 1.0 and 0.3 seconds. Modularity: Galen takes 8
  seconds and wine 3, so all five supported inputs pass.
- WebOnt OWL 1: 162 pass. `miscellaneous/Manifest010`, a timeout before, now gets a checked
  countermodel although the test expects an entailment. The expectation is wrong, see
  `tests/known-errata.md`; `scripts/stage3.py` confirms this at each run and reports `erratum`.
- DL'98: still 31 of 31, in 235 seconds instead of 399.
- The demo is the same as in v0.23, and so are the random-test counts, except for one more unknown in
  `dalidefinetest 300 20`, which has a small fuel limit (see the design notes).

## [0.23.0] - 2026-12-21

Disjunctions of recent conflicts go first.

### Changed
- After a conflict, the search remembers the disjunctions in its refutation and splits them before
  the others.
- After the first such conflict, ∃r.{o} is applied before open disjunctions. It leads to a node that
  exists already.
- The OWL front end drops trivial parts of axioms, such as ≥0 r and C ⊓ ⊤.

### Results
- `WebOnt-description-logic-501` takes 0.2 seconds instead of 4.2, 502 0.2 instead of 6.5, and 504 0.1
  instead of 1.0. All passed OWL 2 tests together take 18 seconds instead of 34.
- No suite outcome changed. The demo and the random-test counts are the same as in v0.22. Wine,
  Galen and `WebOnt-description-logic-661` still time out.

## [0.22.0] - 2026-12-21

Faster search steps. The answers do not change.

### Changed
- The rule finder updates its view of the graph instead of rebuilding it. Only merges rebuild it.
- After a jump over irrelevant branches the proof is rebuilt once, at the root, instead of at every
  skipped branch. If that fails, the search runs again in the old way.
- Nodes without a disjunction that has a false side are remembered between steps.
- The OWL front end drops repeated axioms. Wine with its imports has 2,027 axioms, not 34,855.

### Added
- `dalijumptest` compares the updated view with a new one at every step, and checks late rebuilding.

### Results
- All suite outcomes, the demo and the random-test counts are the same as in v0.21.
- DL'98 takes 401 seconds in total instead of 624. Wine, Galen and `WebOnt-description-logic-661`
  still time out.

## [0.21.0] - 2026-12-21

Indexes for large knowledge bases.

### Changed
- The absorbed TBox has an index by trigger, used by the proof checker too. `TB.index_sound` proves
  that it holds only axioms of the TBox.
- With 500 or more inclusions {a} ⊑ ¬{b}, the rule finder keeps them in a table and adds one to a
  label only at a node that carries both nominals.
- Role closures are looked up by hash, and equal nominals are found in one pass over the facts.

### Added
- `dalidefinetest` also compares the table with plain labels, for 33 different individuals.

### Results
- OWL 2 at 15 seconds per test: Extracredit 14 of 31 (was 13; `WebOnt-miscellaneous-011` positive
  entailment). SWEET takes 1 second instead of 4 on the development machine. All other suite outcomes,
  the demo and the existing random-test counts are the same as in v0.20.

## [0.20.0] - 2026-12-21

Definitions are found among the inclusions, and tables are built once per knowledge base.

### Added
- `KB.define` turns pairs A ⊑ C, C ⊑ A into definitions. `KB.define_models` proves that the models
  stay the same. The OWL front end uses it.
- `dalidefinetest`.

### Changed
- `KB.prep` holds the absorbed TBox and the tables of the rule finder. `Entail.check` and
  `classify` compute it once instead of once per question. Triggers are looked up in buckets.
- `FCtx.make` no longer takes the tested concept; `FCtx.withRoles` adds its roles.
- For knowledge bases with data, names defined by a pair of inclusions are typed as classes of
  objects, so that the pair is still recognized.

### Results
- DL'98: `embassi-3` now finishes and matches the reference, so all 31 are validated (was 30).
- OWL 2 at 15 seconds per test: Approved 347 of 350 (was 341), Extracredit 13 of 31 (was 8), zero
  wrong. No test lost its answer.
- OWL 1 WebOnt: 161 of 281 (was 157). SWEET takes 7 seconds instead of 46.
- The demo and the existing random-test counts are the same as in v0.19.

## [0.19.0] - 2026-12-21

The rule finder remembers which nodes have nothing to do.

### Changed
- `searchJumpWith` and `runJump` pass a state from step to step. `runJump_sound` holds for every
  finder and every state.
- `findStep` skips nodes where the last scan found nothing, until the node, its edges or a
  neighbor changes. It finds the same actions as before.
- `isSatI` and `isSubI` take `memo := false` for proofs that run the reasoner in the kernel, where
  the bookkeeping is slow. The example theorems use it.

### Results
- DL'98: `bike5` to `bike9` now finish and match the reference, so 30 of 31 are validated (was 25).
  The target was 28. `embassi-3` times out. `bike4` takes 33 seconds instead of 238.
- Pellet's SWEET modularity test passes: 1,619 goals.
- All other suite outcomes, the demo and the 24,000 random-test counts are the same as in v0.18.

## [0.18.0] - 2026-12-21

A better search order for disjunctions.

### Added
- The proof step `brR`, a split that tries the right side first.

### Changed
- A disjunction that already follows from the label is not split again, also if the true part is
  nested. Disjunctions with a false side go first.
- If one side asks for new successors and the other does not, the other is tried first.
- If the finished graph gives no model, a second search uses the plain order.

### Results
- DL'98: `bike2` and `bike4` now finish and match the reference, so 25 of 31 are validated (was 23).
  Six time out.
- OWL 2 at 15 seconds per test: Approved 341 of 350 (was 332), none unknown, zero wrong. No test
  lost its answer.
- OWL 1 WebOnt: 157 of 281 (was 155). Two more misc inputs have checked models. Stage 1 is unchanged.
- Random tests: two of 24,000 cases changed, both from unknown to a checked model.

## [0.17.0] - 2026-12-21

Dates, XML literals and the rest of the OWL 2 test syntax.

### Added
- `xsd:dateTime` and `xsd:dateTimeStamp` with order facets and time zones; `noTime` in the proved
  range check.
- `rdf:XMLLiteral`, compared by canonical form, and `xsd:pattern` for finite sets of strings.
- For OWL 2 tests: annotations have no semantics, standalone class expressions assert nothing, and
  imported documents may import others.
- Anonymous individuals in conclusions that no other individual refers to.

### Changed
- `candidates` produces values only as needed.

### Results
- OWL 2 at 15 seconds per test: Approved 332 of 350 (was 320), Proposed 9 of 9 (was 5), zero
  wrong, and no unsupported Approved or Extracredit task is left.
- `WebOnt-description-logic-631` took 14.9 seconds in v0.16 and now exceeds the 15-second limit.
  Its search is the same; both versions need about 14.4 seconds on another machine.
- Demo output, 24,000 random-test counts, Stage 1 and DL'98 are unchanged. In the OWL 1 suites,
  WebOnt miscellaneous-010 is now read but times out.

## [0.16.0] - 2026-12-21

Keys (`HasKey`) in premises, in both OWL readers.

### Added
- `owl.expand_keys`: one concept inclusion for each pair of named individuals. The kernel is
  unchanged. Keys in conclusions are reported as unsupported.
- `tests/test_keys.py`, including unnamed members and unnamed shared values, where a key
  must not apply.

### Results
- OWL 2 at 15 seconds per test: Approved 320 of 350 (was 309), zero wrong. The 11 new passes are
  all the tasks with keys. 69 tasks (was 58) passed through both readers.
- All other OWL 1 and OWL 2 outcomes are unchanged. There is no change in Lean code, so DL'98,
  Stage 1 and the random tests were not affected.

## [0.15.0] - 2026-12-21

Data values: SROIQ(D) with numbers, strings, booleans and floats.

### Added
- `Dali/Data.lean`: values, basic data ranges, and `refute`, a check for contradictory ranges
  with the proof `refute_sound`. `Concept.data` uses the ranges; both model checkers verify values.
- Two proof steps, `clashData` and `valMerge`, and a rule that counts the values left for a node.
- `scripts/datatypes.py`: literals, the integer types, decimal, rational, real, string, plain
  literal, boolean, float and double, the four order facets, and the axioms that keep individuals
  and data values apart.
- Data properties, data ranges and data cardinalities in both OWL readers.
- `dalidatatest` and `tests/test_datatypes.py`.

### Changed
- Cardinalities may be literals of any numeric type with a whole value.

### Results
- OWL 2 at 15 seconds per test: Approved 309 of 350 (was 226), Extracredit 8 of 31 (was 6),
  Proposed 5 of 9 (was 3), no status 19 of 21 (was 16), zero wrong. No task lost its answer.
  58 tasks passed through both readers.
- Seven more Approved and eleven more Extracredit tasks are now read but time out.
- OWL 1 at 120 seconds per test: WebOnt 155 of 281 (was 114), Liebig 29 of 31 (was 27),
  zero wrong. No test lost its answer. Pellet's koala
  modularity test passes. 12 more misc inputs have checked models and one a checked
  inconsistency; none has a reference answer.
- Demo output, 24,000 random-test counts and Stage 1 outcomes are unchanged.
- DL'98 is unchanged: 21 exact, two documented errata, eight timeouts.

## [0.14.0] - 2026-12-21

Self restrictions and the remaining role axioms of SROIQ.

### Added
- `Concept.self` (∃r.Self) and `RBox.disj` (disjoint roles), in the semantics, both model
  checkers and `run_sound`. Reflexive and irreflexive roles are GCIs over Self. An
  asymmetric role is disjoint from its inverse. `Entail.Goal.disj` checks conclusions.
- A third unraveling, `CG.toGraphUnroll`, for KBs with Self or disjoint roles: it builds
  cycles of at least three nodes, which asymmetric roles need.
- In both OWL readers: Self, reflexive, irreflexive, asymmetric and disjoint properties,
  qualified cardinalities, disjoint unions and `owl:members`. In RDF/XML also negative object
  property assertions and annotated axioms.
- The top and bottom object properties, defined by axioms where they are used.
- `daliroletest`: fixed cases, forged steps and three random comparisons.

### Results
- OWL 2 at 15 seconds per test: Approved 226 of 350 (was 208), no status 16 of 21 (was 15),
  zero wrong. No task lost its answer. 47 tasks (was 14) passed through both readers.
- Four more misc inputs have checked models; none has a reference answer.
- Demo output, 24,000 random-test counts and the Stage 1 and 3 outcomes are unchanged.
- DL'98 is unchanged: 21 exact, two documented errata, eight timeouts.

## [0.13.0] - 2026-12-21

Complex role inclusions (role chains), the R of SROIQ.

### Added
- `RBox.chains`: r₁ ∘ … ∘ rₙ ⊑ t, checked in every model by `Graph.check`. The new action
  `Act.chain` adds the implied edge after checking the path; `run_sound` covers it.
- Entailment of chains (`Entail.Goal.chain`) with proofs and checked countermodels.
- `owl:propertyChainAxiom`, `ObjectPropertyChain` and anonymous `owl:inverseOf`
  expressions in chains and restrictions.
- `dalichaintest`: fixed cases, forged steps and two random comparisons between
  equivalent sets of axioms.

### Results
- OWL 2 at 15 seconds per test: Approved 208 of 350 (was 200), Proposed 3 of 9 (was 2),
  no status 15 of 21 (was 13), zero wrong. No task lost its answer.
- Five misc inputs that need chains now have checked models; none has a reference answer.
- Demo output, 24,000 random-test counts and the Stage 1 and 3 outcomes are unchanged.
- DL'98 is unchanged: 21 exact, two documented errata, eight timeouts.

### Limitations
- Regularity and simple roles are not checked. Soundness does not depend on either.
- Some satisfiable inputs with chains of three or more roles are answered "unknown".

## [0.12.0] - 2026-12-21

Stage 5 begins: the NN rule and the W3C OWL 2 test harness.

### Added
- NN rule for named nodes with a cardinality bound and a blockable predecessor. It is
  search code only: every cut, witness and merge is an existing action checked by `exec`.
- `dalinntest`: cuts, distinct roots, merges, both kinds of certificate and termination
  below a named node.
- `scripts/fetch-owl2.sh` (pinned checksum) and `scripts/stage5.sh`, which run the
  Direct Semantics, species DL tasks of the frozen W3C corpus.
- A functional-syntax reader for the object fragment, cross-checked with RDF/XML.

### Results
- OWL 2 at 15 seconds per test: zero wrong. Approved 200 of 350, Extracredit 6 of 31.
  Most of the rest is unsupported, mainly datatypes. See `docs/design.md`.
- NN added no completion on any suite, and changed no answer on 750 random KBs aimed at
  nominals, inverses and number restrictions. Its value so far is coverage of the rule.
- Demo output, 24,000 random-test counts and the Stage 1, 3 and 4 outcomes are unchanged.
- DL'98 is unchanged for all 31 ontologies: 21 exact, two documented errata, eight timeouts
  at 300 seconds. The target of 28 remains unmet.

## [0.11.0] - 2026-12-21

### Added
- Indexed model checking for graphs of eight or more nodes, with a Lean proof of
  equivalence to the direct checker. Definition iteration stops at a fixed point.
- Classification reuses witnesses from checked graphs, proves direct subsumptions
  and tries checked model merges. OWL entailment shares the direct proofs.
- Modularity and misc runners, synthetic regression tests and separate DL'98
  diagnostics for proved discrepancies in reference hierarchies.

### Results
- DL'98 retained all 21 previous completions and added uml-2 and fss-gcis.
  Of 23 validated hierarchies, 21 match exactly and two require documented
  equivalence corrections. Eight timed out at 300 seconds.
- Modularity passed miniTambis. Galen timed out and seven inputs need datatype
  support. Misc passed six checks, with 17 unscored models and 52 unsupported inputs.
  All inputs remain in the suite for Stage 5.
- Demo output, 24,000 random-test counts and the Stage 1 and 3 totals were unchanged.

## [0.10.0] - 2026-12-19

Stage 3 adds OWL 1 reasoning tests for the SHOIQ object fragment.

### Added
- RDF/XML triple reader and printer, OWL mapping, offline import resolution and manifest
  runner. Supported documents round-trip through both the triple and KB representations.
- Lean entailment proofs for GCIs, role inclusions, reverse inclusions and transitivity.
  A negative certificate carries a failed conjunct and a checked model with a witness.
- `daliowl`, `scripts/stage3.sh` and 12 focused reader and certificate tests.

### Results
- All 31 Liebig manifests and all 306 WebOnt manifests are accounted for at 120 seconds
  per test. The extra WebOnt groups are counted separately from the 281 reasoning tests.

| Suite | Pass | Wrong | Unknown | Timeout | Unsupported |
|---|---:|---:|---:|---:|---:|
| Liebig (31) | 27 | 0 | 0 | 2 | 2 |
| WebOnt reasoning (281) | 114 | 0 | 6 | 3 | 158 |
| WebOnt import entailments (3) | 1 | 0 | 0 | 0 | 2 |
| Other WebOnt test types (22) | 0 | 0 | 0 | 0 | 22 |

The six unknowns exceed the OWL worker's cardinality budget of 255. Larger bounds are
never truncated. See `docs/design.md` for unsupported features and timeouts.
All 24,000 random cases retain the baseline counts and the demo is byte-identical.
KRSS retains five passes. DIG retains 45 passes, three unknowns and one unsupported test.
The 12 axiom audits found only standard Lean axioms.
DL'98 retains all 21 completions with ten timeouts and zero new disagreements.

## [0.9.0] - 2026-12-19

Stage 2: **dependency-directed backjumping** with checked refutation trees.

### Added
- Search-only concept/edge/inequality/node dependency labels and reconstruction of refutations
  that omit skipped branch points, including premise tracking through merges and number clashes.
  Reconstruction renumbers surviving nodes when skipped branches allocated nodes; merge
  duplicates retain existing shorter dependency sets.
- `Refutation.check_sound` and `runJump_sound`; `isSatI` now uses the new verified boundary.
  `exec`, `Why.ok`, the original `run_sound`, and finite-model checking are unchanged.
- Experimental semantic branching and closed-refutation reuse; no unknown results are cached.
- `dalijumptest`: skipped-branch, experimental-option and adversarial certificate checks.

### Fixed
- DL'98 classification now includes names mentioned only in expected parent/child lists.
  The previously timing-out `bike1` exposed this inventory bug: 34/55 entries appeared to
  disagree when those primitive names were omitted; all 55 match with the complete vocabulary.
  A small classification fixture covers the missing-name case.

### Results
- DL'98: **21 pass, 0 wrong, 0 unknown, 10 timeout, 0 unsupported**, counting the documented
  ckb-gcis erratum. All 18 baseline completions remain; bike1, bike3 and platt now finish.
  The 28-of-31 target was not met. Semantic branching and refutation reuse finish the same 21.
- KRSS/DIG counts remain 5/0/0/0/0 and 45/0/3/0/1; no new data errata.
- Demo output is byte-identical; focused regressions and all eight theorem axiom audits pass.
- All 24,000 random-test counts unchanged, including SHIQ 2792/200/8 and SHOIQ 2517/464/19.
- `bike1` C41: 7,130 → 267 rule proposals. Semantic branching and closed-refutation reuse
  also take 267 in this probe; both remain disabled by default.
- Experimental semantic branching changes SHIQ to 2790 satisfiable / 200 unsatisfiable /
  1 search unknown / 9 model-check unknowns: extra negated alternatives change search
  and model shape. The search category includes fuel exhaustion and invalid-step/refutation rejection. This regression is confined to the disabled option; default counts do not change.

## [0.8.0] - 2026-12-19

Stage 1: **Pellet KRSS and DIG test suites**, with no changes to reasoning or soundness proofs.

### Added
- Small XML fragment reader/printer and DIG tells/asks reader/printer, with explicit unsupported
  features, UTF-8/Latin-1 input, qualified cardinalities and collision-free inverse-role names.
- `dalidig`, `dalireadtest`, and `scripts/stage1.sh`: isolated queries/classifications, per-test
  timeouts, certificate kinds and pass/wrong/unknown/timeout/unsupported summaries. Supported
  DIG fixtures must preserve the KB and queries through a printer/reader round-trip.
- `scripts/fetch-pellet-data.sh`: sparse checkout of all Pellet test data into ignored `data/`.
  The original fetch script remains a DL'98 compatibility entry point. No data or code vendored.
- `tests/known-errata.md` records the existing ckb-gcis hierarchy discrepancy and its derivation.

### Changed
- DL'98 runner applies an aggregate 12 GiB memory cap and permits at most six jobs.
- `dalibench` retains detailed output and adds a machine-readable result line.

### Results
- krss-tests: **5 pass, 0 wrong, 0 unknown, 0 timeout, 0 unsupported**.
- dig-test (49 queries, 27 KBs): **45 pass, 0 wrong, 3 unknown, 0 timeout, 1 unsupported**.
  Unknowns: `t5`, `t5f`, `t5x` (non-finite-model examples). Unsupported: `fact1-prefixed`
  (XML namespaces, excluded by the Stage 1 reader scope).
- DL'98 regression: all 18 baseline completions reproduced with unchanged hierarchy entry counts.
- `dalitest`: all 24,000 baseline counts unchanged; demo output byte-identical. Reader tests
  pass; all six required theorem axiom audits contain only the three standard Lean axioms.

## [0.7.0] - 2026-12-18

**The DL'98 TBox benchmark**: reading KRSS, classification, and comparison with the expected
hierarchies.

### Added
- `Dali/KRSS.lean`: a reader for KRSS TBoxes (`.tkb`) and expected classifications (`.tree`):
  primitive and defined concepts, disjointness, GCIs, role hierarchies, transitive, inverse and
  functional roles, domains and ranges, `(inv r)`. Concrete domains (`(a f)`, `(min f n)`) are
  only approximated.
- `Dali/Classify.lean`: classification in which every edge is certified. A ⊑ B comes with a proof
  from `isSubI`; A ⋢ B with a model checked against the KB and a node where A holds and B does not
  (`CModel.refute`). The models returned by satisfiability tests and failed subsumption tests
  refute most pairs, so few subsumption tests are needed.
- `dalibench DIR [-v] [NAME…]` (`Bench.lean`), `scripts/fetch-dl98.sh` (downloads the data from the
  Pellet repository; it is not part of this repository) and `scripts/dl98.sh`.
- The rule finder takes tables computed once per query (`FCtx`: role closures, transitive roles,
  the absorbed TBox grouped by trigger). `exec` still checks every step against the KB itself.

### Fixed
- A GCI A ⊑ D whose left-hand side is a defined name (A ≡ C) is now also absorbed through
  `absorbRun`, which unfolds A. Lazy unfolding alone adds D only where A is in a label, but A holds
  in the model wherever C holds, so models failed the check (found on the `bio` ontology).

### Results
- DL'98, 300 s per ontology: 18 of 31 ontologies classified; 17 agree with the expected hierarchy
  on every entry. In `ckb-gcis` the expected hierarchy says LICENSED-VEHICLE and VEHICLE differ,
  but LICENSED-VEHICLE ≡ VEHICLE ⊓ ≥1 LICENSE and VEHICLE ⊑ ≥1 LICENSE, so they are equivalent;
  Dali Reasoner proves it. The other 13 (bike1–9, embassi-3, fss-gcis, platt, uml-2) do not finish
  in 300 s: chronological backtracking without backjumping.
- `dalitest`: counts identical to 0.6.0; 58 s → 24 s.

## [0.6.0] - 2026-12-18

Optimization: **absorption** of GCIs with complex left-hand sides (Horrocks–Tobies, after Pellet's
`absorbTerm`).

### Added
- `Dali/Absorb.lean`: a GCI C ⊑ D is read as the set {C, ¬D} with no common element and rewritten
  step by step: ⊤ is dropped; nominals and primitive atoms absorb the rest; defined names are
  unfolded; conjunctions are flattened; disjunctions are split (kept only if both halves are
  absorbed); ∃r.C with a declared inverse s of r becomes {C, ∃s.(rest)} (role absorption, e.g.
  ∃hasChild.Person ⊑ Parent becomes Person ⊑ ∀hasParent.Parent); otherwise ∃r.C and ≥n r.C give
  domain absorption (the axiom is added only to nodes with an r-neighbor). What is left is
  internalized.
- The absorbed TBox `TB` (triggers, domains, internalized concepts) replaces `KB.lazy`/`KB.tconc`
  in the completion-graph engine; new justification `Why.dom`.
- Soundness: `Absorb.absorbRun_sound` (every emitted axiom holds in every model of the KB, for any
  move-picking heuristic) and `KB.absorb_sound`. "Satisfiable" answers are still checked against
  the original KB.

### Changed
- `Dali/ABox.lean` now states its TBox naturally (∃hasChild.Person ⊑ Parent, Male ⊓ Female ⊑ ⊥)
  instead of the hand-rewritten equivalents. Kernel check of the file on a 30 GB workstation:
  210 s and 7.4 GB with v0.5.1, 7.2 s and 0.75 GB with v0.6.0 (the hand-rewritten form takes 6.8 s).
- `exec`, `run`, `findAct`, `CG.init`, `newNode`, `geNodes` take the absorbed TBox; `run_sound`
  and `exec_sound` take its soundness.

### Tests
- `dalitest` runs in 58 s instead of 79 s (same machine). Group counts are unchanged except:
  - random SHIQ: 2792 satisfiable, 200 unsatisfiable, 8 models failed the check (v0.5.1: 2785, 200,
    15);
  - random SHOIQ: 2517 satisfiable, 464 unsatisfiable, 19 models failed the check (v0.5.1: 2520,
    464, 16).

  All failed checks are of the known kind (≤1 together with an ∃ in the opposite direction: only
  infinite models, or none that the two unravelings find). Absorption changes the shape of the
  completion graph, and with it which inputs fall into that class: 7 SHIQ cases moved out; 4 SHOIQ
  cases moved in and 1 moved out. They are answered "unknown", never wrongly.

## [0.5.1] - 2026-12-18

### Changed
- Migrated to this repository: package and module renamed `ALC` → `Dali`, executables `dali` and
  `dalitest`.
- All comments, messages, examples and documentation translated to English.
- No change in logic or proofs.

## [0.5.0] - 2026-12-18

SHIQ → **SHOIQ** (nominals {a}).

### Added
- Interpretations map each individual name to an element; a model of a knowledge base must map every
  name to exactly one element (`NomOK`).
- ABox assertions written as {a} ⊑ C and {a} ⊑ ∃r.{b} (`KB.inst`, `KB.rel`), giving instance checking
  and consistency checking.
- The completion graph starts with one node per individual name.
- Nominal merge: two nodes whose labels contain the same {a} are merged directly (uniqueness gives the
  proof).
- Nodes with an individual name in their label take no part in blocking.
- Absorption of GCIs whose left side is {a}.
- Finite graph models carry a table of individual names, verified by the checker.
- Example `Dali/ABox.lean` with 8 theorems, including a UNA example: without stating Ed ≠ Fred
  explicitly, the conclusion does not follow. All are proved by `decide +kernel` in 3.5 seconds in
  total; the first version, without nominal absorption, exhausted 30 GB of memory, and a single
  theorem used over 200 GB on a large server.
- Two new random test groups: ABox comparison, 3000 cases, all agree; random SHOIQ, 3000 cases, of
  which 16 are answered "unknown" and the rest carry proofs or checked models.

### Known limitations
- The NN rule is not implemented. Where it would be needed, the reasoner answers "unknown"; it never
  answers wrongly.

## [0.4.0] - 2026-12-18

SHI → **SHIQ** (qualified number restrictions ≥n r.C, ≤n r.C).

### Added
- Two new concept constructors. Their semantics is stated with duplicate-free lists; finite graphs
  count, and the two are proved to agree.
- Inequality list in the completion graph; ≥ rule, ≤ rule (merge or record inequality, two branches),
  choose rule, ≤ clash (pigeonhole principle). Soundness is still covered by the single theorem
  `run_sound`.
- Pairwise blocking when ≤ is present.
- For satisfiable inputs, two unraveling methods are tried and the result is verified by the checker.
- Examples: "a person has at most two parents", "male and female are disjoint"; four "yes" and one
  "no" answers proved by `decide +kernel`.
- Two new random test groups: differential test replacing ∃/∀ by ≥1/≤0 on simple roles, 3000 cases,
  all agree; random SHIQ, 3000 cases, of which 15 are answered "unknown" because SHIQ lacks the
  finite model property, and the rest carry proofs or checked models.

### Changed
- The v0.1/v0.2 engines treat number restrictions as unexpanded concepts.

## [0.3.0] - 2026-12-18

SH → **SHI** (inverse roles).

### Added
- The RBox can declare two roles as inverses.
- New engine: completion-graph tableau (`Dali/SHI.lean`) with global backtracking; ∀ and ∀⁺
  propagate back to the parent node; equality blocking.
- Soundness via a realizability invariant (`run_sound`), valid for any rule-selection strategy, so the
  rule finder needs no proof.
- Edges of finite graph models can be read backward; the checker also verifies inverse-role axioms.
- Example `Dali/Kin.lean`: the ancestry ontology with two inverse pairs.
- Random tests: SHI, 3000 cases plus a separate run of 10,000 cases, all answered with proofs or
  checked models.

### Fixed
- The inverse of a transitive role was not treated as transitive. Random testing caught it: the
  model checker rejected the models, so the reasoner answered "unknown" and never answered wrongly.

## [0.2.0] - 2026-12-18

ALC → **SH**.

### Added
- General TBoxes: GCIs with a non-atomic left side are internalized; GCIs with an atomic left side and
  definitions are absorbed.
- Subset blocking, role hierarchies, transitive roles (∀⁺ rule); soundness theorem `tabK_sound`.
- For satisfiable inputs, the tableau is unraveled into a finite graph and `Graph.check_sound` verifies
  that it satisfies the whole knowledge base, so "K ⊭ C ⊑ D" also carries a proof.
- Example: ancestry ontology.
- Random tests: 6000 cases, no errors.

## [0.1.0] - 2026-12-13

### Added
- ALC description logic reasoner in Lean 4: syntax, Tarski semantics, NNF.
- Tableau deciding satisfiability and subsumption; unsatisfiability comes with the soundness proof
  `tab_sound`, satisfiability with a tree model verified via `holds_iff`.
- Unfolding of definitorial TBoxes (`unfold_sem`).
- Example: family ontology.
- Prior-art survey (DL/OWL formalizations in Lean, Coq and Isabelle) and design notes, now in
  `docs/design.md`.
