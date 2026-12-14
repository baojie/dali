import ALC.Syntax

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

namespace ALC

structure Interp where
  Δ : Type
  conc : String → Δ → Prop
  role : Role → Δ → Δ → Prop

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

def nnf (c : Concept) : Concept := nnfP true c

/-- Polarity: p itself when b = true, and ¬p when b = false -/
def pol (b : Bool) (p : Prop) : Prop := if b then p else ¬ p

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

theorem nnf_sem (I : Interp) (c : Concept) (x : I.Δ) : (nnf c).sem I x ↔ c.sem I x :=
  nnfP_sem I c true x

end ALC
