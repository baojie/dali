# alc — a description logic reasoner in Lean 4 (ALC → SH → SHI → SHIQ) whose answers carry proofs

A small experiment in acad (`acad/labs/2026-12-13-alc`, a submodule). Design notes: `labs/2026-12-13-alc.md` in acad.

v0.4.0 supports the description logic **SHIQ**: ALC plus general TBoxes (GCIs, cyclic definitions), role hierarchies (r ⊑ s), transitive roles, inverse roles
(two roles declared inverse to each other, such as `hasChild` and `hasParent`) and number restrictions (≥n r.C, ≤n r.C). Every answer of the reasoner comes with a proof:

- "unsatisfiable / subsumption holds" comes with a kernel-checked proof that holds in every interpretation satisfying the knowledge base;
- "satisfiable / subsumption does not hold" comes with a finite graph model, and the kernel has checked that it satisfies **every** axiom of the knowledge base.

Lean core only, no Mathlib; no `sorry`, no `native_decide`; `#print axioms` shows only Lean's three standard axioms.

```bash
lake build       # compile and check every proof (about 90 seconds from scratch, mostly the kernel running the reasoner in Kin.lean)
lake exe alc     # family ontology 8 questions, ancestry ontology 7, plus inverse roles 5, plus number restrictions 5: a proof for yes, a printed counter-model for no
lake exe alctest # randomized tests: old vs. new reasoner, random SH / SHI / SHIQ knowledge bases, 18,000 cases
```

| File | Contents |
|---|---|
| `ALC/Syntax.lean` | concepts `Concept` (⊤ ⊥ A ¬ ⊓ ⊔ ∃ ∀; v0.4 adds ≥n, ≤n), notation `⊓ ⊔ ∼`, printing |
| `ALC/Semantics.lean` | interpretations `Interp`, semantics `sem`, `Satisfiable`, `Subsumes`; negation normal form `nnf` and `nnf_sem` |
| `ALC/Tableau.lean` | v0.1: ALC tableau `tab` without a TBox, soundness `tab_sound`, tree-model checking `holds_iff` |
| `ALC/TBox.lean` | v0.1: unfolding of definitorial TBoxes `unfold_sem`, `isSubT` |
| `ALC/Family.lean` | the family ontology example (DL Handbook, ch. 2) |
| `ALC/KB.lean` | v0.2: knowledge bases `KB` (definitions, GCIs, RBox) and their semantics `KB.Models`, `KB.Sat`, `KB.Sub`; super-role closure `sups` and `sups_sound`. v0.3: inverse roles `inv` in the RBox, two-way role closure `upF`/`upB`, inverses of transitive roles `transAll` |
| `ALC/Graph.lean` | v0.2: finite graph models `Graph`, model checking `holds_iff`, KB model checking `check_sound` (v0.3: edges can be read backward, and the check also verifies the inverse-role axioms; v0.4: number restrictions are counted) |
| `ALC/SH.lean` | v0.2: SH tableau `tabK` (internalization, absorption, subset blocking, H, ∀⁺), soundness `tabK_sound`; unraveling the tree into a graph and adding transitive edges; interface `isSatK`, `isSubK` |
| `ALC/Ancestry.lean` | v0.2 examples: the family ontology on the new reasoner; the ancestry ontology (cyclic GCI + H + transitivity) |
| `ALC/SHI.lean` | v0.3: completion-graph tableau, global backtracking, ∀ and ∀⁺ propagated both ways, equality blocking; realizability invariant `CG.Inv`, soundness `run_sound` (holds for any rule finder); interface `isSatI`, `isSubI`. v0.4: inequality list, ≥ rule, ≤ rule (merge or record inequality), choose rule, ≤ clash, pairwise blocking; two unravelings |
| `ALC/Kin.lean` | v0.3 examples: the ancestry ontology plus two pairs of inverse roles; v0.4 adds "a person has at most two parents" and "Male and Female are disjoint" |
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

`decide` makes the Lean kernel actually run the reasoner; write a wrong one and the kernel rejects it. The number-restriction examples use `decide +kernel`
(it skips the elaborator's pre-check and hands the computation straight to the kernel, which would otherwise hit the recursion depth limit); the proof term and the level of trust are the same as with `decide`.

**Known limitations**: SHIQ lacks the finite model property. Some concepts are satisfiable but have only infinite models (for example, every node must have a predecessor while predecessors are limited to at most one);
for others a finite model exists but cannot be unraveled from the blocked tree. In these cases the reasoner answers "unknown", never wrongly. About 0.5% of the random SHIQ tests are like this.
Number restrictions should be used only on simple roles (no transitive sub-roles); this is a syntactic restriction of SHIQ. On transitive roles the reasoner is still sound, but it will mostly answer "unknown".

Concept and role names are strings (`"Person"`, `"hasChild"`); the Lean definitions that stand for them use matching identifiers (`person`, `hasChild`).
