# Dali Reasoner

**A description logic reasoner for OWL, written in Lean 4, whose every answer comes with a proof.**

> Status: pre-release. The code is being migrated from an internal prototype
> (SHIQ as of v0.4; nominals, i.e. SHOIQ, in progress). This repository will receive it shortly.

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

Reasoning results can be turned into theorems (illustrative; final API names are set during the migration):

```lean
-- subsumption holds: the reasoner says yes, `sound` turns that into a statement about all models
theorem grandparent_ancestor :
    K.Sub (.ex "hasParent" (.ex "hasParent" "Noble")) (.ex "hasAncestor" "Noble") :=
  (isSub K _ _).sound (by decide)

-- subsumption fails: the reasoner returns a counter-model, `refute` turns that into a negation
theorem not_ancestor_parent : ¬ K.Sub (.ex "hasAncestor" "Noble") (.ex "hasParent" "Noble") :=
  (isSub K _ _).refute (by decide)
```

## Expressivity

| Version | Logic | Adds |
|---|---|---|
| 0.1 | ALC | tableau, definitorial TBox |
| 0.2 | SH | general TBox (GCIs, absorption), subset blocking, role hierarchy, transitive roles |
| 0.3 | SHI | inverse roles, completion-graph tableau with global backtracking, equality blocking |
| 0.4 | SHIQ | qualified number restrictions, pairwise blocking |
| 0.5 | SHOIQ | nominals (in progress) |

## Roadmap

- SROIQ (OWL 2 DL): complex role inclusions, self restrictions, datatypes.
- Optimizations from established reasoners such as Pellet, FaCT++ and HermiT: absorption variants,
  dependency-directed backjumping, caching, model merging.
- Standard test suites: the W3C OWL 2 conformance tests, the Pellet test data, the DL'98 benchmark.
- OWL 2 front end: reading ontologies in the standard syntaxes.

## Related work

- [VEL](https://arxiv.org/abs/2412.08739): a formally verified OWL 2 EL reasoner in Coq.
- [lean-sroiq-sdd](https://github.com/bio-ontology-research-group/lean-sroiq-sdd): Lean
  formalization of EL reasoning; [arXiv 2608.17741](https://arxiv.org/abs/2608.17741) covers a
  consequence-based calculus for ALCHOQ.
- [Kobayashi-MaRust](https://arxiv.org/abs/2612.07506): an OWL 2 DL reasoner in Rust and Lean 4,
  written by coding agents, with partial Lean proofs.
- Verified ALC tableaux in Isabelle and PVS.

## Lineage

Dali Reasoner continues *Phoenix*, an unfinished federated ALC tableau reasoner begun in 2006 at
Iowa State University.

## License

[Apache License 2.0](LICENSE).
