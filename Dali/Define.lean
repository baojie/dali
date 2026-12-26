import Dali.Absorb
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Definitions among the GCIs (v0.20)

Some input languages only have inclusions: A ≡ C arrives as A ⊑ C and C ⊑ A. The second one is
then a choice (¬C ⊔ A) at every node. As a definition it costs nothing: it is unfolded only where
A or ¬A occurs, and the model gets the extension of A from C afterwards (`fixDefs`).

The three passes scan the GCIs once per candidate, which is quadratic. Compiled code uses hash
indexes instead: `choose` is unproved, so it is only `implemented_by`; the two filters that the
theorem depends on are proved equal to the indexed ones (`@[csimp]`).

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

/-- The second components, grouped by the first -/
def group {β : Type} (l : List (String × β)) : Std.HashMap String (List β) :=
  l.foldr (fun p m => m.insert p.1 (p.2 :: m.getD p.1 [])) ∅

theorem mem_group {β : Type} (a : String) (x : β) :
    ∀ l : List (String × β), x ∈ (group l).getD a [] ↔ (a, x) ∈ l
  | [] => by simp [group]
  | (b, y) :: l => by
    have ih := mem_group a x l
    simp only [group, List.foldr_cons, Std.HashMap.getD_insert] at ih ⊢
    by_cases h : b = a
    · subst h
      simp [ih]
    · have h' : a ≠ b := fun e => h e.symm
      simp [h, h', ih]

/-- The GCIs indexed by the atom on their right side and by the atom on their left side -/
structure Index where
  below : Std.HashMap String (List Concept)
  above : Std.HashMap String (List Concept)

def lefts (gcis : List (Concept × Concept)) : List (String × Concept) :=
  gcis.filterMap fun q => match q.2 with | .atom a => some (a, q.1) | _ => none

def rights (gcis : List (Concept × Concept)) : List (String × Concept) :=
  gcis.filterMap fun q => match q.1 with | .atom a => some (a, q.2) | _ => none

def index (K : KB) : Index := ⟨group (lefts K.gcis), group (rights K.gcis)⟩

theorem mem_below (K : KB) (a : String) (c : Concept) :
    c ∈ (index K).below.getD a [] ↔ (c, .atom a) ∈ K.gcis := by
  simp only [index, mem_group, lefts, List.mem_filterMap]
  constructor
  · rintro ⟨⟨l, r⟩, hq, h⟩
    cases r <;> simp at h
    obtain ⟨rfl, rfl⟩ := h; exact hq
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_above (K : KB) (a : String) (d : Concept) :
    d ∈ (index K).above.getD a [] ↔ (.atom a, d) ∈ K.gcis := by
  simp only [index, mem_group, rights, List.mem_filterMap]
  constructor
  · rintro ⟨⟨l, r⟩, hq, h⟩
    cases l <;> simp at h
    obtain ⟨rfl, rfl⟩ := h; exact hq
  · intro h; exact ⟨_, h, rfl⟩

def coveredIn (I : Index) (p : String × Concept) : Bool :=
  (I.below.getD p.1 []).contains p.2 &&
  p.2.conjuncts.all fun e => (I.above.getD p.1 []).any fun d => d.conjuncts.contains e

theorem coveredIn_eq (K : KB) (p : String × Concept) : coveredIn (index K) p = covered K p := by
  rw [Bool.eq_iff_iff]
  simp only [coveredIn, covered, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
    List.any_eq_true, beq_iff_eq, mem_below, mem_above]
  refine and_congr_right fun _ => forall_congr' fun e => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨d, hd, he⟩; exact ⟨(.atom p.1, d), hd, rfl, he⟩
  · rintro ⟨⟨l, d⟩, hq, hl, he⟩
    subst hl; exact ⟨d, hq, he⟩

/-- `ds.any (implied · q)`, looking up only the definitions of the names q mentions -/
def impliedBy (D : Std.HashMap String (List Concept)) (q : Concept × Concept) : Bool :=
  (match q.2 with
    | .atom a => (D.getD a []).any fun c => q.1 == c
    | _ => false) ||
  (match q.1 with
    | .atom a => (D.getD a []).any fun c => q.2.conjuncts.all fun e => c.conjuncts.contains e
    | _ => false)

theorem impliedBy_eq (ds : List (String × Concept)) (q : Concept × Concept) :
    impliedBy (group ds) q = ds.any (implied · q) := by
  obtain ⟨l, r⟩ := q
  rw [Bool.eq_iff_iff]
  simp only [impliedBy, implied, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (h | h)
    · cases r <;> simp only [Bool.false_eq_true] at h
      next a =>
        obtain ⟨c, hc, he⟩ := List.any_eq_true.1 h
        exact ⟨(a, c), (mem_group a c ds).1 hc, .inl ⟨beq_iff_eq.1 he, rfl⟩⟩
    · cases l <;> simp only [Bool.false_eq_true] at h
      next a =>
        obtain ⟨c, hc, he⟩ := List.any_eq_true.1 h
        exact ⟨(a, c), (mem_group a c ds).1 hc, .inr ⟨rfl, he⟩⟩
  · rintro ⟨⟨a, c⟩, hp, h | h⟩
    · obtain ⟨h1, h2⟩ := h
      refine .inl ?_
      subst h2
      exact List.any_eq_true.2 ⟨c, (mem_group a c ds).2 hp, beq_iff_eq.2 h1⟩
    · obtain ⟨h1, h2⟩ := h
      refine .inr ?_
      subst h1
      exact List.any_eq_true.2 ⟨c, (mem_group a c ds).2 hp, h2⟩

/-- Whether `target` is reachable from the names in `todo` through the definitions -/
partial def reaches (deps : Std.HashMap String (List String)) (target : String) :
    List String → Std.HashSet String → Bool
  | [], _ => false
  | a :: todo, seen =>
    if a == target then true
    else if seen.contains a then reaches deps target todo seen
    else reaches deps target (deps.getD a [] ++ todo) (seen.insert a)

/-- `choose` with hash tables: the same choices in the same order -/
def chooseFast (K : KB) : List (String × Concept) :=
  let cands := K.gcis.filterMap fun q => match q with
    | (c, .atom a) => if c.isAtom || c == .top || K.defs.any (·.1 == a) then none else some (a, c)
    | _ => none
  let I := index K
  let add := fun (m : Std.HashMap String (List String)) (p : String × Concept) =>
    m.insert p.1 ((names p.2).eraseDups ++ m.getD p.1 [])
  let r := cands.foldl (init := (#[], (∅ : Std.HashSet String), K.defs.foldl add ∅))
    fun (ds, defined, deps) p =>
      if defined.contains p.1 || !coveredIn I p || reaches deps p.1 (names p.2) ∅ then (ds, defined, deps)
      else (ds.push p, defined.insert p.1, add deps p)
  r.1.toList

/-- Choose definitions one by one, skipping second definitions and cycles. Unproved: only the
performance depends on it -/
@[implemented_by chooseFast]
def choose (K : KB) : List (String × Concept) :=
  let cands := K.gcis.filterMap fun q => match q with
    | (c, .atom a) => if c.isAtom || c == .top || K.defs.any (·.1 == a) then none else some (a, c)
    | _ => none
  cands.foldl (fun ds p =>
    if ds.any (·.1 == p.1) || !covered K p then ds
    else if (closure (ds ++ K.defs) 100000 (names p.2) []).contains p.1 then ds
    else ds ++ [p]) []

end Define

namespace Define

/-- The definitions to add and the GCIs that stay -/
def split (K : KB) (cands : List (String × Concept)) :
    List (String × Concept) × List (Concept × Concept) :=
  let ds := cands.filter (covered K)
  (ds, K.gcis.filter fun q => !ds.any (implied · q))

def splitFast (K : KB) (cands : List (String × Concept)) :
    List (String × Concept) × List (Concept × Concept) :=
  let I := index K
  let ds := cands.filter (coveredIn I)
  let D := group ds
  (ds, K.gcis.filter fun q => !impliedBy D q)

@[csimp] theorem split_eq_fast : @split = @splitFast := by
  funext K cands
  have h : coveredIn (index K) = covered K := funext (coveredIn_eq K)
  simp only [split, splitFast, h, impliedBy_eq]

end Define

open Define in
/-- Turn pairs of GCIs into definitions -/
def KB.define (K : KB) : KB :=
  let r := split K (choose K)
  { K with defs := K.defs ++ r.1, gcis := r.2 }

open Define in
theorem KB.define_models (K : KB) (I : Interp) : K.define.Models I ↔ K.Models I := by
  have hdefs : K.define.defs = K.defs ++ (choose K).filter (covered K) := rfl
  have hgcis : K.define.gcis =
      K.gcis.filter (fun q => !((choose K).filter (covered K)).any (implied · q)) := rfl
  have key : ModelsDefs I K.define.defs ∧ ModelsGCIs I K.define.gcis ↔
      ModelsDefs I K.defs ∧ ModelsGCIs I K.gcis := by
    rw [hdefs, hgcis]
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
