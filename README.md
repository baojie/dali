# alc — an ALC description logic reasoner in Lean 4 whose answers carry proofs

A small experiment in acad (`acad/labs/2026-12-13-alc`, a submodule). Design notes: `labs/2026-12-13-alc.md` in acad.

ALC is the core of the family of description logics behind OWL 2 DL. This implements the syntax of ALC, its Tarski semantics and a tableau reasoner.
Every answer of the reasoner comes with a proof: "unsatisfiable / subsumption holds" comes with a kernel-checked proof; "satisfiable / subsumption does not hold"
comes with a checked finite model (a counter-model).

```bash
lake build       # compile and check every proof (a few seconds)
lake exe alc     # 8 questions on the family ontology: a proof for yes, a printed counter-model for no
```

| File | Contents |
|---|---|
| `ALC/Syntax.lean` | concepts `Concept` (⊤ ⊥ A ¬ ⊓ ⊔ ∃ ∀), notation `⊓ ⊔ ∼`, printing |
| `ALC/Semantics.lean` | interpretations `Interp`, semantics `sem`, `Satisfiable`, `Subsumes`; negation normal form `nnf` and `nnf_sem` |
| `ALC/Tableau.lean` | tree models `Model`, model checking `holds` and `holds_iff`; tableau `tab` and soundness `tab_sound`; interface `isSat`, `isSub` |
| `ALC/TBox.lean` | definitorial TBoxes (A ≡ C), unfolding `unfold` and `unfold_sem`; subsumption under a TBox `isSubT` |
| `ALC/Family.lean` | the family ontology example (concept names are strings) and theorems proved with the reasoner |
| `Main.lean` | demo program |

Ask directly in Lean: `#eval match ALC.isSubT ALC.Family.T ALC.Family.grandmother ALC.Family.parent with | .yes _ => "yes" | _ => "no"`.
Turning reasoning results into theorems: `(isSubT T c d).sound (by decide)`, see `ALC/Family.lean`.

Concept and role names are strings (`"Person"`, `"hasChild"`); the Lean definitions that stand for them use matching identifiers (`person`, `parent`).
