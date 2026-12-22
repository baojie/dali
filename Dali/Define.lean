import Dali.Absorb

/-!
# Definitions among the GCIs (v0.20)

Some input languages only have inclusions: A ≡ C arrives as A ⊑ C and C ⊑ A. The second one is
then a choice (¬C ⊔ A) at every node. As a definition it costs nothing: it is unfolded only where
A or ¬A occurs, and the model gets the extension of A from C afterwards (`fixDefs`).

`KB.define` finds such pairs and moves them to `defs`. `KB.define_models` proves that the models
stay the same, so answers about `K.define` are answers about `K`.
-/

namespace Dali
open Concept

def Concept.conjuncts : Concept → List Concept
  | .and c d => c.conjuncts ++ d.conjuncts
  | c => [c]

theorem Concept.conjuncts_sem (I : Interp) (x : I.Δ) :
    ∀ c : Concept, c.sem I x ↔ ∀ e ∈ c.conjuncts, e.sem I x
  | .and c d => by
    simp only [conjuncts, sem, List.mem_append]
    rw [conjuncts_sem I x c, conjuncts_sem I x d]
    exact ⟨fun h e he => he.elim (h.1 e) (h.2 e), fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩⟩
  | .top | .bot | .atom _ | .nom _ | .neg _ | .or .. | .ex .. | .all .. | .atLeast .. | .atMost ..
  | .self _ | .data _ => by simp [conjuncts]

namespace Define

/-- C ⊑ A is a GCI, and every conjunct of C follows from A by some GCI A ⊑ D -/
def covered (K : KB) (p : String × Concept) : Bool :=
  K.gcis.contains (p.2, .atom p.1) &&
  p.2.conjuncts.all fun e => K.gcis.any fun q => q.1 == .atom p.1 && q.2.conjuncts.contains e

/-- The GCI q follows from the definition p -/
def implied (p : String × Concept) (q : Concept × Concept) : Bool :=
  (q.1 == p.2 && q.2 == .atom p.1) ||
  (q.1 == .atom p.1 && q.2.conjuncts.all fun e => p.2.conjuncts.contains e)

def names : Concept → List String
  | .atom a => [a]
  | .neg c | .ex _ c | .all _ c | .atLeast _ _ c | .atMost _ _ c => names c
  | .and c d | .or c d => names c ++ names d
  | _ => []

/-- The names that the names in `todo` depend on -/
def closure (defs : List (String × Concept)) : Nat → List String → List String → List String
  | 0, _, seen => seen
  | _, [], seen => seen
  | n+1, a :: todo, seen =>
    if seen.contains a then closure defs n todo seen else
    closure defs n (((defs.filter (·.1 == a)).flatMap fun p => (names p.2).eraseDups) ++ todo) (a :: seen)

/-- Choose definitions one by one, skipping second definitions and cycles. Unproved: only the
performance depends on it -/
def choose (K : KB) : List (String × Concept) :=
  let cands := K.gcis.filterMap fun q => match q with
    | (c, .atom a) => if c.isAtom || c == .top || K.defs.any (·.1 == a) then none else some (a, c)
    | _ => none
  cands.foldl (fun ds p =>
    if ds.any (·.1 == p.1) || !covered K p then ds
    else if (closure (ds ++ K.defs) 100000 (names p.2) []).contains p.1 then ds
    else ds ++ [p]) []

end Define

open Define in
/-- Turn pairs of GCIs into definitions -/
def KB.define (K : KB) : KB :=
  let ds := (choose K).filter (covered K)
  { K with defs := K.defs ++ ds, gcis := K.gcis.filter fun q => !ds.any (implied · q) }

open Define in
theorem KB.define_models (K : KB) (I : Interp) : K.define.Models I ↔ K.Models I := by
  have key : ModelsDefs I K.define.defs ∧ ModelsGCIs I K.define.gcis ↔
      ModelsDefs I K.defs ∧ ModelsGCIs I K.gcis := by
    constructor
    · rintro ⟨hd, hg⟩
      refine ⟨fun p hp => hd p (List.mem_append_left _ hp), fun q hq x hx => ?_⟩
      by_cases h : ((choose K).filter (covered K)).any (implied · q) = true
      · obtain ⟨p, hp, hi⟩ := List.any_eq_true.1 h
        have hp := hd p (List.mem_append_right _ hp) x
        simp only [implied, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
          List.contains_iff_mem] at hi
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2]; rw [h1] at hx; exact hp.2 hx
        · rw [h1] at hx
          exact (conjuncts_sem I x _).2 fun e he => (conjuncts_sem I x _).1 (hp.1 hx) e (h2 e he)
      · exact hg q (List.mem_filter.2 ⟨hq, by simpa using h⟩) x hx
    · rintro ⟨hd, hg⟩
      refine ⟨fun p hp => ?_, fun q hq => hg q (List.mem_filter.1 hq).1⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact hd p hp
      · have hc := (List.mem_filter.1 hp).2
        simp only [covered, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
          List.any_eq_true, beq_iff_eq] at hc
        intro x
        refine ⟨fun hx => (conjuncts_sem I x _).2 fun e he => ?_, fun hx => hg _ hc.1 x hx⟩
        obtain ⟨q, hq, h1, h2⟩ := hc.2 e he
        exact (conjuncts_sem I x _).1 (hg q hq x (by rw [h1]; exact hx)) e h2
  constructor
  · intro h; have := key.1 ⟨h.1, h.2.1⟩; exact ⟨this.1, this.2, h.2.2⟩
  · intro h; have := key.2 ⟨h.1, h.2.1⟩; exact ⟨this.1, this.2, h.2.2⟩

theorem KB.define_sat (K : KB) (c : Concept) : K.define.Sat c ↔ K.Sat c := by
  constructor
  · rintro ⟨I, hI, x, hx⟩; exact ⟨I, (K.define_models I).1 hI, x, hx⟩
  · rintro ⟨I, hI, x, hx⟩; exact ⟨I, (K.define_models I).2 hI, x, hx⟩

end Dali
