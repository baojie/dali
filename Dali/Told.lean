import Dali.KB

namespace Dali

open Concept

/-- Only descend through conjunctions. A disjunct need not hold individually. -/
def conjunct (d : Concept) : Concept → Bool
  | .and l r => conjunct d l || conjunct d r
  | c => c == d

theorem conjunct_sound {I : Interp} {x : I.Δ} {c d : Concept}
    (h : conjunct d c = true) (hc : c.sem I x) : d.sem I x := by
  induction c <;> simp only [conjunct, beq_iff_eq, Bool.or_eq_true] at h
  case and l r il ir =>
    rcases h with h | h
    · exact il h hc.1
    · exact ir h hc.2
  all_goals exact h ▸ hc

/-- A direct proof from a definition, an explicit inclusion, or a logical identity. -/
def told? (K : KB) (c d : Concept) : Option (PLift (K.Sub c d)) := Id.run do
  if h : c = d then return some ⟨fun _ _ _ hc => h ▸ hc⟩
  if h : d = .top then return some ⟨by subst d; exact fun _ _ _ _ => True.intro⟩
  if h : c = .bot then return some ⟨by subst c; exact fun _ _ _ h => False.elim h⟩
  if h : K.defs.any (fun p => c == .atom p.1 && conjunct d p.2) = true then
    return some ⟨by
      obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      rw [he.1]
      exact fun _ hi x hc => conjunct_sound he.2 ((hi.1 p hp x).1 hc)⟩
  if h : K.gcis.any (fun p => c == p.1 && conjunct d p.2) = true then
    return some ⟨by
      obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      rw [he.1]
      exact fun _ hi x hc => conjunct_sound he.2 (hi.2.1 p hp x hc)⟩
  return none

end Dali
