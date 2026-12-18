# alc — a description logic reasoner in Lean 4 (ALC → SH → SHI) whose answers carry proofs

A small experiment in acad (`acad/labs/2026-12-13-alc`, a submodule). Design notes: `labs/2026-12-13-alc.md` in acad.

v0.3.0 supports the description logic **SHI**: ALC plus general TBoxes (GCIs, cyclic definitions), role hierarchies (r ⊑ s), transitive roles and inverse roles
(two roles declared inverse to each other, such as `hasChild` and `hasParent`). Every answer of the reasoner comes with a proof:

- "unsatisfiable / subsumption holds" comes with a kernel-checked proof that holds in every interpretation satisfying the knowledge base;
- "satisfiable / subsumption does not hold" comes with a finite graph model, and the kernel has checked that it satisfies **every** axiom of the knowledge base.

Lean core only, no Mathlib; no `sorry`, no `native_decide`; `#print axioms` shows only Lean's three standard axioms.

```bash
lake build       # compile and check every proof (about 30 seconds, mostly the Lean core library)
lake exe alc     # family ontology 8 questions, ancestry ontology 7, with inverse roles 5: a proof for yes, a printed counter-model for no
lake exe alctest # randomized tests: old vs. new reasoner, random SH / SHI knowledge bases, 12,000 cases
```

| File | Contents |
|---|---|
| `ALC/Syntax.lean` | concepts `Concept` (⊤ ⊥ A ¬ ⊓ ⊔ ∃ ∀), notation `⊓ ⊔ ∼`, printing |
| `ALC/Semantics.lean` | interpretations `Interp`, semantics `sem`, `Satisfiable`, `Subsumes`; negation normal form `nnf` and `nnf_sem` |
| `ALC/Tableau.lean` | v0.1: ALC tableau `tab` without a TBox, soundness `tab_sound`, tree-model checking `holds_iff` |
| `ALC/TBox.lean` | v0.1: unfolding of definitorial TBoxes `unfold_sem`, `isSubT` |
| `ALC/Family.lean` | the family ontology example (DL Handbook, ch. 2) |
| `ALC/KB.lean` | v0.2: knowledge bases `KB` (definitions, GCIs, RBox) and their semantics `KB.Models`, `KB.Sat`, `KB.Sub`; super-role closure `sups` and `sups_sound`. v0.3: inverse roles `inv` in the RBox, two-way role closure `upF`/`upB`, inverses of transitive roles `transAll` |
| `ALC/Graph.lean` | v0.2: finite graph models `Graph`, model checking `holds_iff`, KB model checking `check_sound` (v0.3: edges can be read backward, and the check also verifies the inverse-role axioms) |
| `ALC/SH.lean` | v0.2: SH tableau `tabK` (internalization, absorption, subset blocking, H, ∀⁺), soundness `tabK_sound`; unraveling the tree into a graph and adding transitive edges; interface `isSatK`, `isSubK` |
| `ALC/Ancestry.lean` | v0.2 examples: the family ontology on the new reasoner; the ancestry ontology (cyclic GCI + H + transitivity) |
| `ALC/SHI.lean` | v0.3: completion-graph tableau, global backtracking, ∀ and ∀⁺ propagated both ways, equality blocking; realizability invariant `CG.Inv`, soundness `run_sound` (holds for any rule finder); interface `isSatI`, `isSubI` |
| `ALC/Kin.lean` | v0.3 examples: the ancestry ontology plus two pairs of inverse roles |
| `Main.lean`, `Test.lean` | demo program, randomized tests |

Turning reasoning results into theorems:

```lean
-- subsumption holds: the reasoner says yes, `sound` turns that into a statement about all models
theorem grandparent_ancestor :
    K.Sub (.ex "hasParent" (.ex "hasParent" "Noble")) (.ex "hasAncestor" "Noble") :=
  (isSubK K _ _).sound (by decide)

-- subsumption fails: the reasoner returns a counter-model, `refute` turns that into a negation
theorem not_ancestor_parent : ¬ K.Sub (.ex "hasAncestor" "Noble") (.ex "hasParent" "Noble") :=
  (isSubK K _ _).refute (by decide)
```

`decide` makes the Lean kernel actually run the reasoner; write a wrong one and the kernel rejects it.

Concept and role names are strings (`"Person"`, `"hasChild"`); the Lean definitions that stand for them use matching identifiers (`person`, `hasChild`).
