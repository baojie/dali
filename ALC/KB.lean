import ALC.Semantics

/-!
# Knowledge bases: definitions, general TBoxes, RBoxes (v0.2)

v0.1 accepted only definitorial, acyclic TBoxes. In this version a knowledge base `KB` has three
parts:

- `defs`: definitions A ≡ C, which may be cyclic;
- `gcis`: general concept inclusions C ⊑ D (GCIs), where both sides may be complex concepts;
- `rbox`: role inclusions r ⊑ s (H) and transitive roles Trans(t) (the "S" in SH).

ALC extended with general TBoxes, role hierarchies and transitive roles is the description logic
**SH**. What is still missing on the way to SROIQ is inverse roles (I), number restrictions (Q),
nominals (O) and complex role inclusions (R).

The semantics is still Tarskian: an interpretation `I` satisfies a KB (`KB.Models`) iff it
satisfies each of its axioms. Satisfiability and subsumption are defined over **all
interpretations satisfying the KB**, independently of any reasoner.
-/

namespace ALC
open Concept

/-- An RBox: role inclusions `incl` (each (r, s) stands for r ⊑ s) and transitive roles `trans` -/
structure RBox where
  incl : List (Role × Role) := []
  trans : List Role := []
  deriving Repr, Inhabited

structure KB where
  /-- Definitions: each (A, C) stands for A ≡ C -/
  defs : List (String × Concept) := []
  /-- General concept inclusions: each (C, D) stands for C ⊑ D -/
  gcis : List (Concept × Concept) := []
  rbox : RBox := {}
  deriving Inhabited

namespace KB

def ModelsDefs (I : Interp) (defs : List (String × Concept)) : Prop :=
  ∀ p ∈ defs, ∀ x, I.conc p.1 x ↔ p.2.sem I x

def ModelsGCIs (I : Interp) (gcis : List (Concept × Concept)) : Prop :=
  ∀ p ∈ gcis, ∀ x, p.1.sem I x → p.2.sem I x

def ModelsRBox (I : Interp) (R : RBox) : Prop :=
  (∀ p ∈ R.incl, ∀ x y, I.role p.1 x y → I.role p.2 x y) ∧
  (∀ t ∈ R.trans, ∀ x y z, I.role t x y → I.role t y z → I.role t x z)

/-- Interpretation I satisfies knowledge base K -/
def Models (K : KB) (I : Interp) : Prop :=
  ModelsDefs I K.defs ∧ ModelsGCIs I K.gcis ∧ ModelsRBox I K.rbox

/-- C is satisfiable w.r.t. K: some interpretation satisfying K has an element belonging to C -/
def Sat (K : KB) (c : Concept) : Prop := ∃ I, K.Models I ∧ ∃ x : I.Δ, c.sem I x

/-- K ⊨ C ⊑ D: in every interpretation satisfying K, the extension of C is contained in that of D -/
def Sub (K : KB) (c d : Concept) : Prop := ∀ I, K.Models I → ∀ x : I.Δ, c.sem I x → d.sem I x

theorem sub_iff (K : KB) (c d : Concept) : K.Sub c d ↔ ¬ K.Sat (c ⊓ ∼d) := by
  constructor
  · rintro h ⟨I, hI, x, hc, hd⟩; exact hd (h I hI x hc)
  · intro h I hI x hc
    exact Classical.byContradiction fun hd => h ⟨I, hI, x, hc, hd⟩

end KB

/-! ## Closure under the role hierarchy -/

def supStep (ax : List (Role × Role)) (l : List Role) : List Role :=
  l ++ ((ax.filter fun p => l.contains p.1 && !l.contains p.2).map (·.2)).eraseDups

def supsN (ax : List (Role × Role)) : Nat → List Role → List Role
  | 0, l => l
  | n+1, l => supsN ax n (supStep ax l)

/-- All superroles of r, including r itself: follow chains of r ⊑ s for |incl| steps -/
def sups (R : RBox) (r : Role) : List Role := supsN R.incl R.incl.length [r]

theorem supsN_sound {I : Interp} {ax : List (Role × Role)}
    (hax : ∀ p ∈ ax, ∀ x y, I.role p.1 x y → I.role p.2 x y) (r : Role) :
    ∀ n l, (∀ s ∈ l, ∀ x y, I.role r x y → I.role s x y) →
      ∀ s ∈ supsN ax n l, ∀ x y, I.role r x y → I.role s x y := by
  intro n
  induction n with
  | zero => intro l hl; exact hl
  | succ n ih =>
    intro l hl
    apply ih
    intro s hs x y hr
    simp only [supStep, List.mem_append, List.mem_eraseDups, List.mem_map, List.mem_filter,
      Bool.and_eq_true, List.contains_iff_mem] at hs
    rcases hs with hs | ⟨p, ⟨hp, hc, _⟩, rfl⟩
    · exact hl s hs x y hr
    · exact hax p hp x y (hl _ hc x y hr)

/-- Superroles really are superroles: for every s in `sups R r`, r ⊆ s in every interpretation satisfying the RBox -/
theorem sups_sound {I : Interp} {R : RBox} (hR : KB.ModelsRBox I R) {r s : Role}
    (h : s ∈ sups R r) : ∀ x y, I.role r x y → I.role s x y :=
  supsN_sound hR.1 r _ [r] (by simp) s h

theorem self_mem_supsN (ax : List (Role × Role)) (r : Role) :
    ∀ n l, r ∈ l → r ∈ supsN ax n l := by
  intro n
  induction n with
  | zero => intro l h; exact h
  | succ n ih => intro l h; exact ih _ (by simp [supStep, h])

theorem self_mem_sups (R : RBox) (r : Role) : r ∈ sups R r :=
  self_mem_supsN _ r _ _ (by simp)

end ALC
