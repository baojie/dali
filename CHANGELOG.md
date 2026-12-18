# Changelog

All notable changes to this project are documented in this file.
The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
Versions 0.1.0 through 0.5.0 were developed as an internal lab prototype; their history is preserved
in git. Design notes for each version are in [docs/design.md](docs/design.md).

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
