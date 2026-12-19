# Dali Reasoner

**A description logic reasoner for OWL, written in Lean 4, whose every answer comes with a proof.**

> Status: pre-release, v0.7.0 (SHOIQ, with absorption; runs the DL'98 TBox benchmark). Migrated from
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

Requires Lean 4.36 (see `lean-toolchain`); no other dependencies.

```
lake build          # compile and check every proof (about a minute; the examples run the reasoner in the kernel)
lake exe dali       # demo: 32 questions over five example ontologies, with proofs or counter-models
lake exe dalitest   # randomized tests: 24,000 cases, differential and model-checked (about 30 s)
scripts/fetch-dl98.sh && scripts/dl98.sh   # DL'98 TBox benchmark (data downloaded, not vendored)
```

On the DL'98 TBox benchmark (31 KRSS ontologies), 18 are classified within 300 s each, and every
edge of each hierarchy is certified: subsumptions by proofs, non-subsumptions by checked models.
17 agree with the expected hierarchies entirely; in the 18th the expected hierarchy is wrong about
one equivalence. See `docs/design.md`.

## Layout

| File | Contents |
|---|---|
| `Dali/Syntax.lean`, `Dali/Semantics.lean` | concepts, Tarski semantics, negation normal form |
| `Dali/Tableau.lean`, `Dali/TBox.lean` | v0.1 ALC tableau, definitorial TBox unfolding |
| `Dali/KB.lean` | knowledge bases: GCIs, role box (inclusions, transitivity, inverses), ABox as nominal GCIs |
| `Dali/Graph.lean` | finite models and the proved model checker `Graph.check_sound` |
| `Dali/SH.lean` | v0.2 SH tableau (`tabK_sound`) |
| `Dali/KRSS.lean`, `Dali/Classify.lean` | v0.7 KRSS reader; certified classification |
| `Dali/Absorb.lean` | v0.6 absorption of GCIs (atoms, nominals, definitions, roles, domains); `KB.absorb_sound` |
| `Dali/SHI.lean` | completion-graph engine for SHOIQ; soundness `run_sound` for any rule finder |
| `Dali/Family.lean`, `Ancestry.lean`, `Kin.lean`, `ABox.lean` | example ontologies and theorems |
| `Main.lean`, `Test.lean`, `Bench.lean` | demo, randomized tests, DL'98 benchmark |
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

Known limitations: no NN-rule yet (nominals + inverses + number restrictions may give *unknown*);
number restrictions should be on simple roles (not checked); termination and completeness are not proved.
See `docs/design.md`.

## Roadmap

- SROIQ (OWL 2 DL): complex role inclusions, self restrictions, datatypes.
- Optimizations from established reasoners such as Pellet, FaCT++ and HermiT: dependency-directed
  backjumping, semantic branching, caching, model merging, told subsumers.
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

## License

[Apache License 2.0](LICENSE).
