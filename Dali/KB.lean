import Dali.Semantics

/-!
# Knowledge bases: definitions, general TBoxes, RBoxes (v0.2)

v0.1 accepted only definitorial, acyclic TBoxes. In this version a knowledge base `KB` has three
parts:

- `defs`: definitions A ≡ C, which may be cyclic;
- `gcis`: general concept inclusions C ⊑ D (GCIs), where both sides may be complex concepts;
- `rbox`: role inclusions r ⊑ s (H), transitive roles Trans(t) (the "S" in SH), and inverse roles
  r ≡ s⁻ (I, v0.3).

ALC extended with general TBoxes, role hierarchies and transitive roles is the description logic
**SH**; adding inverse roles gives **SHI**. What is still missing on the way to SROIQ is number
restrictions (Q, v0.4), nominals (O, v0.5) and complex role inclusions (R, v0.13).

Inverse roles do not change the concept syntax: as with OWL's `InverseObjectProperties`, one
declares two role names to be inverses of each other, e.g. `hasChild` and `hasParent`. One can
always give r⁻ a fresh name and declare the two inverses, so the expressive power is that of SHI.

The semantics is still Tarskian: an interpretation `I` satisfies a KB (`KB.Models`) iff it
satisfies each of its axioms. Satisfiability and subsumption are defined over **all
interpretations satisfying the KB**, independently of any reasoner.
-/

namespace Dali
open Concept

/-- An RBox: role inclusions `incl` (each (r, s) stands for r ⊑ s), transitive roles `trans`, and
inverse roles `inv` (each (r, s) says that s is the inverse of r: r(x, y) iff s(y, x)) -/
structure RBox where
  incl : List (Role × Role) := []
  trans : List Role := []
  inv : List (Role × Role) := []
  /-- Role chains (v0.13): each ([r₁, …, rₙ], t) stands for r₁ ∘ … ∘ rₙ ⊑ t -/
  chains : List (List Role × Role) := []
  /-- Disjoint roles (v0.14): no pair is related by both r and s. Asymmetry of r is
  disjointness from an inverse of r. -/
  disj : List (Role × Role) := []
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

/-- The composition of a list of roles -/
def Path {α : Type} (ρ : Role → α → α → Prop) : List Role → α → α → Prop
  | [], x, y => x = y
  | r :: rs, x, y => ∃ z, ρ r x z ∧ Path ρ rs z y

def ModelsRBox (I : Interp) (R : RBox) : Prop :=
  (∀ p ∈ R.incl, ∀ x y, I.role p.1 x y → I.role p.2 x y) ∧
  (∀ t ∈ R.trans, ∀ x y z, I.role t x y → I.role t y z → I.role t x z) ∧
  (∀ p ∈ R.inv, ∀ x y, I.role p.1 x y ↔ I.role p.2 y x) ∧
  (∀ p ∈ R.chains, ∀ x y, Path I.role p.1 x y → I.role p.2 x y) ∧
  (∀ p ∈ R.disj, ∀ x y, I.role p.1 x y → ¬ I.role p.2 x y)

/-- Each nominal denotes exactly one element (v0.5) -/
def NomOK (I : Interp) : Prop := ∀ a, ∃ x, I.nm a x ∧ ∀ y, I.nm a y → y = x

/-- Different elements stand for different data values (v0.15) -/
def ValOK (I : Interp) : Prop := ∀ x y v, I.val x = some v → I.val y = some v → x = y

/-- Interpretation I satisfies knowledge base K -/
def Models (K : KB) (I : Interp) : Prop :=
  ModelsDefs I K.defs ∧ ModelsGCIs I K.gcis ∧ ModelsRBox I K.rbox ∧ NomOK I ∧ ValOK I

/-- C is satisfiable w.r.t. K: some interpretation satisfying K has an element belonging to C -/
def Sat (K : KB) (c : Concept) : Prop := ∃ I, K.Models I ∧ ∃ x : I.Δ, c.sem I x

/-- K ⊨ C ⊑ D: in every interpretation satisfying K, the extension of C is contained in that of D -/
def Sub (K : KB) (c d : Concept) : Prop := ∀ I, K.Models I → ∀ x : I.Δ, c.sem I x → d.sem I x

theorem sub_iff (K : KB) (c d : Concept) : K.Sub c d ↔ ¬ K.Sat (c ⊓ ∼d) := by
  constructor
  · rintro h ⟨I, hI, x, hc, hd⟩; exact hd (h I hI x hc)
  · intro h I hI x hc
    exact Classical.byContradiction fun hd => h ⟨I, hI, x, hc, hd⟩

/-! ### ABoxes (v0.5): written with nominals

"a belongs to C" is {a} ⊑ C, and "a is related to b by r" is {a} ⊑ ∃r.{b}. The instance check
"K ⊨ a : C" is K.Sub {a} C, and consistency of the knowledge base is K.Sat ⊤. -/

/-- Add the assertion "a belongs to C" -/
def inst (K : KB) (a : String) (c : Concept) : KB := { K with gcis := K.gcis ++ [(.nom a, c)] }

/-- Add the assertion "a is related to b by r" -/
def rel (K : KB) (a : String) (r : Role) (b : String) : KB :=
  { K with gcis := K.gcis ++ [(.nom a, .ex r (.nom b))] }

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

/-! ## Closure with inverse roles (v0.3)

With inverse roles, "what follows from r(x, y)" must be tracked in both directions: every s in
`upF r` satisfies r(x, y) → s(x, y), and every s in `upB r` satisfies r(x, y) → s(y, x). Starting
from ([r], []), repeatedly apply three steps: go up along r ⊑ s (on each side separately), and
switch to the other side at an inverse pair. For example, if `hasChild` and `hasParent` are
inverses, hasParent ⊑ hasAncestor, and `hasAncestor` and `hasDescendant` are inverses, then
`upF hasChild` contains `hasDescendant`:
hasChild(x, y) → hasParent(y, x) → hasAncestor(y, x) → hasDescendant(x, y).
-/

/-- Switch sides along inverse pairs: if the roles in l hold on (x, y), the roles in the result hold on (y, x) -/
def invF (ax : List (Role × Role)) (l : List Role) : List Role :=
  (ax.filter fun p => l.contains p.1).map (·.2) ++ (ax.filter fun p => l.contains p.2).map (·.1)

def roleStep (R : RBox) (p : List Role × List Role) : List Role × List Role :=
  ((p.1 ++ (R.incl.filter fun q => p.1.contains q.1).map (·.2) ++ invF R.inv p.2).eraseDups,
   (p.2 ++ (R.incl.filter fun q => p.2.contains q.1).map (·.2) ++ invF R.inv p.1).eraseDups)

def roleClo (R : RBox) : Nat → List Role × List Role → List Role × List Role
  | 0, p => p
  | n+1, p =>
    let p' := roleStep R p
    if p'.1.length == p.1.length && p'.2.length == p.2.length then p else roleClo R n p'

def roleBound (R : RBox) : Nat := 4 * (R.incl.length + R.inv.length) + 2

def roleUp (R : RBox) (r : Role) : List Role × List Role := roleClo R (roleBound R) ([r], [])

/-- The s with r(x, y) → s(x, y) -/
def upF (R : RBox) (r : Role) : List Role := (roleUp R r).1
/-- The s with r(x, y) → s(y, x) -/
def upB (R : RBox) (r : Role) : List Role := (roleUp R r).2

/-- The closure invariant: the first list holds on (x, y), the second on (y, x) -/
def RoleOK (I : Interp) (r : Role) (p : List Role × List Role) : Prop :=
  ∀ x y, I.role r x y → (∀ s ∈ p.1, I.role s x y) ∧ (∀ s ∈ p.2, I.role s y x)

theorem invF_flip {I : Interp} {ax : List (Role × Role)}
    (hax : ∀ p ∈ ax, ∀ x y, I.role p.1 x y ↔ I.role p.2 y x) {l : List Role} {x y : I.Δ}
    (hl : ∀ t ∈ l, I.role t x y) : ∀ s ∈ invF ax l, I.role s y x := by
  intro s hs
  simp only [invF, List.mem_append, List.mem_map, List.mem_filter, List.contains_iff_mem] at hs
  rcases hs with ⟨p, ⟨hp, hc⟩, rfl⟩ | ⟨p, ⟨hp, hc⟩, rfl⟩
  · exact (hax p hp x y).1 (hl _ hc)
  · exact (hax p hp y x).2 (hl _ hc)

theorem incl_up {I : Interp} {ax : List (Role × Role)}
    (hax : ∀ p ∈ ax, ∀ x y, I.role p.1 x y → I.role p.2 x y) {l : List Role} {x y : I.Δ}
    (hl : ∀ t ∈ l, I.role t x y) : ∀ s ∈ (ax.filter fun q => l.contains q.1).map (·.2), I.role s x y := by
  intro s hs
  simp only [List.mem_map, List.mem_filter, List.contains_iff_mem] at hs
  obtain ⟨p, ⟨hp, hc⟩, rfl⟩ := hs
  exact hax p hp x y (hl _ hc)

theorem roleStep_ok {I : Interp} {R : RBox} (hR : KB.ModelsRBox I R) {r : Role}
    {p : List Role × List Role} (h : RoleOK I r p) : RoleOK I r (roleStep R p) := by
  intro x y hr
  obtain ⟨hf, hb⟩ := h x y hr
  constructor
  · intro s hs
    simp only [roleStep, List.mem_eraseDups, List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    · exact hf s hs
    · exact incl_up hR.1 hf s hs
    · exact invF_flip hR.2.2.1 hb s hs
  · intro s hs
    simp only [roleStep, List.mem_eraseDups, List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    · exact hb s hs
    · exact incl_up hR.1 hb s hs
    · exact invF_flip hR.2.2.1 hf s hs

theorem roleClo_ok {I : Interp} {R : RBox} (hR : KB.ModelsRBox I R) {r : Role} :
    ∀ n p, RoleOK I r p → RoleOK I r (roleClo R n p) := by
  intro n
  induction n with
  | zero => intro p h; exact h
  | succ n ih =>
    intro p h
    simp only [roleClo]
    split
    · exact h
    · exact ih _ (roleStep_ok hR h)

theorem upF_sound {I : Interp} {R : RBox} (hR : KB.ModelsRBox I R) {r s : Role}
    (h : s ∈ upF R r) : ∀ x y, I.role r x y → I.role s x y := fun x y hr =>
  (roleClo_ok hR _ ([r], []) (fun x y hr => ⟨by simpa using hr, by simp⟩) x y hr).1 s h

theorem upB_sound {I : Interp} {R : RBox} (hR : KB.ModelsRBox I R) {r s : Role}
    (h : s ∈ upB R r) : ∀ x y, I.role r x y → I.role s y x := fun x y hr =>
  (roleClo_ok hR _ ([r], []) (fun x y hr => ⟨by simpa using hr, by simp⟩) x y hr).2 s h

/-- The transitive roles, plus the inverses of transitive roles (which are also transitive) -/
def transAll (R : RBox) : List Role :=
  R.trans ++ (R.inv.filter fun p => R.trans.contains p.1).map (·.2) ++
    (R.inv.filter fun p => R.trans.contains p.2).map (·.1)

theorem transAll_sound {I : Interp} {R : RBox} (hR : KB.ModelsRBox I R) {t : Role}
    (h : t ∈ transAll R) : ∀ x y z, I.role t x y → I.role t y z → I.role t x z := by
  simp only [transAll, List.mem_append, List.mem_map, List.mem_filter, List.contains_iff_mem] at h
  rcases h with (h | ⟨p, ⟨hp, ht⟩, rfl⟩) | ⟨p, ⟨hp, ht⟩, rfl⟩
  · exact hR.2.1 t h
  · intro x y z hxy hyz
    have hv := hR.2.2.1 p hp
    exact (hv z x).1 (hR.2.1 _ ht _ _ _ ((hv z y).2 hyz) ((hv y x).2 hxy))
  · intro x y z hxy hyz
    have hv := hR.2.2.1 p hp
    exact (hv x z).2 (hR.2.1 _ ht _ _ _ ((hv y z).1 hyz) ((hv x y).1 hxy))

end Dali
