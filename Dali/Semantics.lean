import Dali.Syntax

/-!
# Semantics of ALC (Tarskian semantics) and negation normal form

An interpretation `I` consists of a domain `Δ`, together with an extension in `Δ` for each atomic
concept and a binary relation on `Δ` for each role.
`c.sem I x` reads "x belongs to concept c". Satisfiability, subsumption and equivalence are all
defined in terms of it.

Negation normal form (NNF) pushes ¬ inward until it sits directly in front of atomic concepts; the
tableau reasoner works only on NNF. `nnf_sem` proves that the transformation preserves semantics.
This requires the law of excluded middle (¬∀ ⇒ ∃¬), which is fine: the semantics of ALC is
classical anyway.
-/

namespace Dali

structure Interp where
  Δ : Type
  conc : String → Δ → Prop
  role : Role → Δ → Δ → Prop
  /-- The elements denoted by nominal a (v0.5). A model of a knowledge base additionally requires there to be exactly one; see `KB.NomOK` -/
  nm : String → Δ → Prop
  /-- The data value an element stands for, if any (v0.15). Only the values that occur need to be in
  the domain; a knowledge base requires different elements to have different values, see `KB.ValOK` -/
  val : Δ → Option Value

namespace Concept

def sem (I : Interp) : Concept → I.Δ → Prop
  | top, _ => True
  | bot, _ => False
  | atom a, x => I.conc a x
  | neg c, x => ¬ c.sem I x
  | and c d, x => c.sem I x ∧ d.sem I x
  | or c d, x => c.sem I x ∨ d.sem I x
  | ex r c, x => ∃ y, I.role r x y ∧ c.sem I y
  | all r c, x => ∀ y, I.role r x y → c.sem I y
  -- at least n distinct r-successors belong to C
  | atLeast n r c, x => ∃ l : List I.Δ, l.Nodup ∧ n ≤ l.length ∧ ∀ y ∈ l, I.role r x y ∧ c.sem I y
  -- every list of distinct r-successors belonging to C has at most n elements
  | atMost n r c, x => ∀ l : List I.Δ, l.Nodup → (∀ y ∈ l, I.role r x y ∧ c.sem I y) → l.length ≤ n
  | nom a, x => I.nm a x
  | self r, x => I.role r x x
  | data a, x => ∃ v, I.val x = some v ∧ a.mem v = true

end Concept

open Concept

/-- C is satisfiable: some element of some interpretation belongs to C -/
def Satisfiable (c : Concept) : Prop := ∃ (I : Interp) (x : I.Δ), c.sem I x

/-- C ⊑ D: in every interpretation, the extension of C is contained in the extension of D -/
def Subsumes (c d : Concept) : Prop := ∀ (I : Interp) (x : I.Δ), c.sem I x → d.sem I x

/-- Subsumption reduces to unsatisfiability: C ⊑ D ⇔ C ⊓ ¬D is unsatisfiable -/
theorem subsumes_iff (c d : Concept) : Subsumes c d ↔ ¬ Satisfiable (c ⊓ ∼d) := by
  constructor
  · intro h ⟨I, x, hc, hd⟩; exact hd (h I x hc)
  · intro h I x hc
    exact Classical.byContradiction fun hd => h ⟨I, x, hc, hd⟩

/-! ## Negation normal form -/

/-- ≥n r.C, written as ∃r.C for n = 1 (v0.24). The tableau treats ∃ and ∀ better than numbers -/
def mkLeast (r : Role) (c : Concept) : Nat → Concept
  | 0 => .top
  | 1 => .ex r c
  | n => .atLeast n r c

/-- ≤n r.C, written as ∀r.¬C for n = 0; `d` is the negation of C -/
def mkMost (r : Role) (c d : Concept) : Nat → Concept
  | 0 => .all r d
  | n => .atMost n r c

/-- `nnfP true c` is the NNF of c, and `nnfP false c` is the NNF of ¬c -/
def nnfP : Bool → Concept → Concept
  | true, .top => .top
  | false, .top => .bot
  | true, .bot => .bot
  | false, .bot => .top
  | true, .atom a => .atom a
  | false, .atom a => .neg (.atom a)
  | b, .neg c => nnfP (!b) c
  | true, .and c d => .and (nnfP true c) (nnfP true d)
  | false, .and c d => .or (nnfP false c) (nnfP false d)
  | true, .or c d => .or (nnfP true c) (nnfP true d)
  | false, .or c d => .and (nnfP false c) (nnfP false d)
  | true, .ex r c => .ex r (nnfP true c)
  | false, .ex r c => .all r (nnfP false c)
  | true, .all r c => .all r (nnfP true c)
  | false, .all r c => .ex r (nnfP false c)
  | true, .atLeast n r c => mkLeast r (nnfP true c) n
  | false, .atLeast 0 _ _ => .bot
  | false, .atLeast (n+1) r c => mkMost r (nnfP true c) (nnfP false c) n
  | true, .atMost n r c => mkMost r (nnfP true c) (nnfP false c) n
  | false, .atMost n r c => mkLeast r (nnfP true c) (n+1)
  | true, .nom a => .nom a
  | false, .nom a => .neg (.nom a)
  | true, .self r => .self r
  | false, .self r => .neg (.self r)
  | true, .data a => .data a
  | false, .data a => .neg (.data a)

def nnf (c : Concept) : Concept := nnfP true c

/-- Polarity: p itself when b = true, and ¬p when b = false -/
def pol (b : Bool) (p : Prop) : Prop := if b then p else ¬ p

theorem mkLeast_sem (I : Interp) (r : Role) (c : Concept) (n : Nat) (x : I.Δ) :
    (mkLeast r c n).sem I x ↔ (Concept.atLeast n r c).sem I x := by
  match n with
  | 0 => simp only [mkLeast, sem, true_iff]; exact ⟨[], by simp, by simp, by simp⟩
  | 1 =>
    simp only [mkLeast, sem]
    constructor
    · rintro ⟨y, hr, hc⟩; exact ⟨[y], by simp, by simp, by simpa using ⟨hr, hc⟩⟩
    · rintro ⟨l, _, hl, hs⟩
      cases l with
      | nil => simp at hl
      | cons y l => exact ⟨y, hs y (by simp)⟩
  | n+2 => rfl

theorem mkMost_sem (I : Interp) (r : Role) (c d : Concept) (n : Nat) (x : I.Δ)
    (h : ∀ y, d.sem I y ↔ ¬ c.sem I y) : (mkMost r c d n).sem I x ↔ (Concept.atMost n r c).sem I x := by
  match n with
  | 0 =>
    simp only [mkMost, sem, h]
    constructor
    · intro ha l _ hs
      cases l with
      | nil => simp
      | cons y l => exact absurd (hs y (by simp)).2 (ha y (hs y (by simp)).1)
    · intro ha y hr hc
      have := ha [y] (by simp) (by simpa using ⟨hr, hc⟩)
      simp at this
  | n+1 => rfl

theorem nnfP_sem (I : Interp) (c : Concept) :
    ∀ (b : Bool) (x : I.Δ), (nnfP b c).sem I x ↔ pol b (c.sem I x) := by
  induction c with
  | top => intro b x; cases b <;> simp [nnfP, sem, pol]
  | bot => intro b x; cases b <;> simp [nnfP, sem, pol]
  | atom a => intro b x; cases b <;> simp [nnfP, sem, pol]
  | neg c ih =>
    intro b x; cases b <;> simp [nnfP, sem, pol, ih]
  | and c d ihc ihd =>
    intro b x; cases b <;> simp [nnfP, sem, pol, ihc, ihd]
    exact ⟨fun h hc => h.resolve_left (· hc),
           fun h => (Classical.em (c.sem I x)).elim (fun hc => .inr (h hc)) .inl⟩
  | or c d ihc ihd =>
    intro b x; cases b <;> simp [nnfP, sem, pol, ihc, ihd]
  | ex r c ih =>
    intro b x; cases b <;> simp [nnfP, sem, pol, ih]
  | all r c ih =>
    intro b x; cases b <;> simp [nnfP, sem, pol, ih, Classical.not_forall]
  | atLeast n r c ih =>
    intro b x
    have ih' : ∀ y, (nnfP true c).sem I y ↔ c.sem I y := fun y => by simpa [pol] using ih true y
    have ih'' : ∀ y, (nnfP false c).sem I y ↔ ¬ (nnfP true c).sem I y := fun y => by
      rw [ih']; simpa [pol] using ih false y
    cases b
    · cases n with
      | zero => simp only [nnfP, sem, pol]; exact ⟨False.elim, fun h => h ⟨[], by simp, by simp, by simp⟩⟩
      | succ n =>
        simp only [nnfP, mkMost_sem I r _ _ n x ih'', sem, pol, ih']
        constructor
        · rintro h ⟨l, hn, hl, hs⟩; have := h l hn hs; omega
        · intro h l hn hs
          exact Classical.byContradiction fun hl => h ⟨l, hn, by omega, hs⟩
    · simp only [nnfP, mkLeast_sem, sem, pol, ih', ite_true]
  | nom a => intro b x; cases b <;> simp [nnfP, sem, pol]
  | self r => intro b x; cases b <;> simp [nnfP, sem, pol]
  | data a => intro b x; cases b <;> simp [nnfP, sem, pol]
  | atMost n r c ih =>
    intro b x
    have ih' : ∀ y, (nnfP true c).sem I y ↔ c.sem I y := fun y => by simpa [pol] using ih true y
    have ih'' : ∀ y, (nnfP false c).sem I y ↔ ¬ (nnfP true c).sem I y := fun y => by
      rw [ih']; simpa [pol] using ih false y
    cases b
    · simp only [nnfP, mkLeast_sem, sem, pol, ih']
      constructor
      · rintro ⟨l, hn, hl, hs⟩ h; have := h l hn hs; omega
      · intro h
        exact Classical.byContradiction fun hne => h fun l hn hs =>
          Classical.byContradiction fun hl => hne ⟨l, hn, by omega, hs⟩
    · simp only [nnfP, mkMost_sem I r _ _ n x ih'', sem, pol, ih', ite_true]

theorem nnf_sem (I : Interp) (c : Concept) (x : I.Δ) : (nnf c).sem I x ↔ c.sem I x :=
  nnfP_sem I c true x

end Dali
