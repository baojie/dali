import Dali.Graph

/-!
# Axioms indexed by a name they need (v0.44)

`relevantSet` tests every axiom of the knowledge base against the labels of every graph it checks. An
axiom whose left side needs a name (`guardOf`) can only be relevant when that name labels some node, so
the axioms are grouped by that name once, and a check reads only the groups of the names in the graph.
`checkIdx` is `Graph.check` on the axioms found through the index; `checkIdx_sound` says a true answer
is a true answer of `Graph.check`, so `Graph.check_sound` applies.

This is a separate file on purpose: a change to `Graph.lean` changed the machine code of the hot function
`Graph.related` and made classification of some ontologies 18 percent slower, with no change in what
the code does.
-/

namespace Dali
open Concept
namespace Graph

/-- A name that must label some node for `c` to hold somewhere -/
def guardOf : Concept → Option String
  | .atom a => some a
  | .and c d => match guardOf c with
    | some a => some a
    | none => guardOf d
  | .ex _ c => guardOf c
  | _ => none

theorem mayHoldS_guard (S : Std.HashSet String) :
    ∀ (c : Concept) (a : String), guardOf c = some a → mayHoldS S c = true → S.contains a = true
  | .atom b, a, h, hm => by
    simp only [guardOf, Option.some.injEq] at h
    subst h; simpa [mayHoldS] using hm
  | .and c d, a, h, hm => by
    simp only [mayHoldS, Bool.and_eq_true] at hm
    simp only [guardOf] at h
    cases hc : guardOf c with
    | some b =>
      rw [hc] at h
      simp only [Option.some.injEq] at h; subst h
      exact mayHoldS_guard S c _ hc hm.1
    | none =>
      rw [hc] at h
      exact mayHoldS_guard S d _ h hm.2
  | .ex _ c, a, h, hm => by
    simp only [guardOf] at h
    simp only [mayHoldS] at hm
    exact mayHoldS_guard S c a h hm
  | .bot, _, h, _ => by simp [guardOf] at h
  | .top, _, h, _ => by simp [guardOf] at h
  | .neg _, _, h, _ => by simp [guardOf] at h
  | .or .., _, h, _ => by simp [guardOf] at h
  | .all .., _, h, _ => by simp [guardOf] at h
  | .atLeast .., _, h, _ => by simp [guardOf] at h
  | .atMost .., _, h, _ => by simp [guardOf] at h
  | .nom _, _, h, _ => by simp [guardOf] at h
  | .self _, _, h, _ => by simp [guardOf] at h
  | .data _, _, h, _ => by simp [guardOf] at h

/-- Items grouped by a name, and the items that need no name -/
structure AxIdx (α : Type) where
  free : List α
  keyed : Std.HashMap String (List α)

def AxIdx.add {α : Type} (key : α → Option String) (ix : AxIdx α) (p : α) : AxIdx α :=
  match key p with
  | none => { ix with free := p :: ix.free }
  | some a => { ix with keyed := ix.keyed.alter a fun o => some (p :: o.getD []) }  -- in place: one reference

/-- Built from the reversed list because `add` puts an item in front: each group keeps the order of `l` -/
def AxIdx.build {α : Type} (key : α → Option String) (l : List α) : AxIdx α :=
  l.reverse.foldl (AxIdx.add key) { free := [], keyed := {} }

/-- The items grouped under a name of `S`, walking the smaller of the two sides -/
def AxIdx.keyedCands {α : Type} (ix : AxIdx α) (S : Std.HashSet String) : List α :=
  if S.size ≤ ix.keyed.size then S.toList.flatMap fun a => ix.keyed.getD a []
  else ix.keyed.toList.flatMap fun q => if S.contains q.1 then q.2 else []

/-- The items that need no name, and those grouped under a name of `S` -/
def AxIdx.cands {α : Type} (ix : AxIdx α) (S : Std.HashSet String) : List α :=
  ix.free ++ ix.keyedCands S

def AxIdx.Has {α : Type} (key : α → Option String) (ix : AxIdx α) (p : α) : Prop :=
  (key p = none ∧ p ∈ ix.free) ∨ ∃ a, key p = some a ∧ p ∈ ix.keyed.getD a []

theorem AxIdx.has_add {α : Type} (key : α → Option String) (ix : AxIdx α) (p q : α)
    (h : AxIdx.Has key ix q) : AxIdx.Has key (ix.add key p) q := by
  unfold AxIdx.add
  cases hp : key p with
  | none => rcases h with ⟨h1, h2⟩ | ⟨a, h1, h2⟩
            · exact Or.inl ⟨h1, List.mem_cons_of_mem _ h2⟩
            · exact Or.inr ⟨a, h1, h2⟩
  | some b =>
    rcases h with ⟨h1, h2⟩ | ⟨a, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨a, h1, ?_⟩
      simp only [Std.HashMap.getD_alter]
      split
      · rename_i hb
        have : b = a := by simpa using hb
        subst this
        simp only [Option.getD_some]
        rw [← Std.HashMap.getD_eq_getD_getElem?]
        exact List.mem_cons_of_mem _ h2
      · exact h2

theorem AxIdx.has_add_self {α : Type} (key : α → Option String) (ix : AxIdx α) (p : α) :
    AxIdx.Has key (ix.add key p) p := by
  unfold AxIdx.add
  cases hp : key p with
  | none => exact Or.inl ⟨hp, List.mem_cons_self⟩
  | some b =>
    refine Or.inr ⟨b, hp, ?_⟩
    simp only [Std.HashMap.getD_alter, beq_self_eq_true, if_true, Option.getD_some]
    exact List.mem_cons_self

theorem AxIdx.has_foldl {α : Type} (key : α → Option String) (l : List α) :
    ∀ (ix : AxIdx α) (p : α), (p ∈ l ∨ AxIdx.Has key ix p) → AxIdx.Has key (l.foldl (AxIdx.add key) ix) p := by
  induction l with
  | nil =>
    intro ix p h
    rcases h with h | h
    · simp at h
    · exact h
  | cons x t ih =>
    intro ix p h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr (AxIdx.has_add_self key ix p)
      · exact Or.inl h
    · exact Or.inr (AxIdx.has_add key ix x p h)

theorem AxIdx.build_cands {α : Type} (key : α → Option String) (l : List α) (S : Std.HashSet String)
    (p : α) (hp : p ∈ l) (hk : ∀ a, key p = some a → S.contains a = true) :
    p ∈ (AxIdx.build key l).cands S := by
  have h := AxIdx.has_foldl key l.reverse { free := [], keyed := {} } p (Or.inl (List.mem_reverse.2 hp))
  change AxIdx.Has key (AxIdx.build key l) p at h
  generalize AxIdx.build key l = ix at h ⊢
  unfold AxIdx.cands AxIdx.keyedCands
  rcases h with ⟨_, h2⟩ | ⟨a, h1, h2⟩
  · exact List.mem_append_left _ h2
  · apply List.mem_append_right
    split
    · simp only [List.mem_flatMap]
      exact ⟨a, Std.HashSet.mem_toList.2 (Std.HashSet.mem_iff_contains.2 (hk a h1)), h2⟩
    · simp only [List.mem_flatMap]
      rw [Std.HashMap.getD_eq_getD_getElem?] at h2
      cases hm : ix.keyed[a]? with
      | none => rw [hm] at h2; simp at h2
      | some l =>
        rw [hm] at h2
        refine ⟨(a, l), Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hm, ?_⟩
        simp only [hk a h1, if_true]
        exact h2

theorem AxIdx.build_free {α : Type} (key : α → Option String) (l : List α) (p : α) (hp : p ∈ l)
    (hn : key p = none) : p ∈ (AxIdx.build key l).free := by
  have h := AxIdx.has_foldl key l.reverse { free := [], keyed := {} } p (Or.inl (List.mem_reverse.2 hp))
  change AxIdx.Has key (AxIdx.build key l) p at h
  rcases h with ⟨_, h2⟩ | ⟨a, h1, _⟩
  · exact h2
  · rw [hn] at h1; cases h1

theorem AxIdx.build_keyed {α : Type} (key : α → Option String) (l : List α) (S : Std.HashSet String)
    (p : α) (hp : p ∈ l) (a : String) (hk : key p = some a) (hs : S.contains a = true) :
    p ∈ (AxIdx.build key l).keyedCands S := by
  have h := AxIdx.has_foldl key l.reverse { free := [], keyed := {} } p (Or.inl (List.mem_reverse.2 hp))
  change AxIdx.Has key (AxIdx.build key l) p at h
  generalize AxIdx.build key l = ix at h ⊢
  unfold AxIdx.keyedCands
  rcases h with ⟨h1, _⟩ | ⟨a', h1, h2⟩
  · rw [hk] at h1; cases h1
  · rw [hk] at h1
    have h1' : a' = a := by simpa using h1.symm
    rw [h1'] at h2
    split
    · simp only [List.mem_flatMap]
      exact ⟨a, Std.HashSet.mem_toList.2 (Std.HashSet.mem_iff_contains.2 hs), h2⟩
    · simp only [List.mem_flatMap]
      rw [Std.HashMap.getD_eq_getD_getElem?] at h2
      cases hm : ix.keyed[a]? with
      | none => rw [hm] at h2; simp at h2
      | some l =>
        rw [hm] at h2
        refine ⟨(a, l), Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hm, ?_⟩
        simp only [hs, if_true]
        exact h2

/-- An inclusion whose left side is a single name -/
def isAtomLHS (p : Concept × Concept) : Bool := match p.1 with | .atom _ => true | _ => false

def atomKey (p : Concept × Concept) : Option String := match p.1 with | .atom a => some a | _ => none

/-- The index of the axioms of one knowledge base, with the proof that it misses none of the axioms a
graph can make relevant. Inclusions whose left side is a name `A` are relevant exactly when `A` labels
a node, so the index returns them as they are; the others, and the definitions, are filtered as before -/
structure RelIdx (K : KB) where
  gciA : AxIdx (Concept × Concept)
  gciO : AxIdx (Concept × Concept)
  defA : AxIdx (String × Concept)
  defB : AxIdx (String × Concept)
  gciCover : ∀ (g : Graph), ∀ p ∈ K.gcis, mayHold g p.1 = true →
    p ∈ gciA.keyedCands (labelSet g) ∨ p ∈ gciO.cands (labelSet g)
  defCover : ∀ (g : Graph), ∀ p ∈ K.defs, (mayHold g (.atom p.1) || mayHold g p.2) = true →
    p ∈ defA.keyedCands (labelSet g) ∨ (p ∈ defB.cands (labelSet g) ∧ (labelSet g).contains p.1 = false)

def RelIdx.make (K : KB) : RelIdx K where
  gciA := AxIdx.build atomKey (K.gcis.filter isAtomLHS)
  gciO := AxIdx.build (fun p => guardOf p.1) (K.gcis.filter fun p => !isAtomLHS p)
  defA := AxIdx.build (fun p => some p.1) K.defs
  defB := AxIdx.build (fun p => guardOf p.2) K.defs
  gciCover := by
    intro g p hp hm
    rw [← mayHoldS_eq g] at hm
    cases hl : isAtomLHS p
    · right
      apply AxIdx.build_cands _ _ _ p (by simp [List.mem_filter, hp, hl])
      intro a ha
      exact mayHoldS_guard _ _ a ha hm
    · left
      obtain ⟨c, d⟩ := p
      cases c <;> simp [isAtomLHS] at hl
      rename_i a
      exact AxIdx.build_keyed atomKey (K.gcis.filter isAtomLHS) _ (Concept.atom a, d)
        (by simp [List.mem_filter, hp, isAtomLHS]) a rfl (by simpa [mayHoldS] using hm)
  defCover := by
    intro g p hp hm
    by_cases hc : (labelSet g).contains p.1 = true
    · left
      exact AxIdx.build_keyed _ _ _ p hp p.1 rfl hc
    · right
      refine ⟨?_, by simpa using hc⟩
      simp only [Bool.or_eq_true] at hm
      rcases hm with hm | hm
      · rw [← mayHoldS_eq g] at hm
        exact absurd (by simpa [mayHoldS] using hm) hc
      · rw [← mayHoldS_eq g] at hm
        apply AxIdx.build_cands _ _ _ p hp
        intro a ha
        exact mayHoldS_guard _ _ a ha hm

/-- The relevant axioms read through the index -/
def RelIdx.relevant {K : KB} (ix : RelIdx K) (g : Graph) : KB :=
  let S := labelSet g
  let fg := fun (p : Concept × Concept) => mayHoldS S p.1
  let fd := fun (p : String × Concept) => !S.contains p.1 && (mayHoldS S p.2)
  { K with gcis := ix.gciA.keyedCands S ++ (ix.gciO.cands S).filter fg,
           defs := ix.defA.keyedCands S ++ (ix.defB.cands S).filter fd }

theorem checkGCIs_of_cover (R : RBox) (g : Graph) (A K : List (Concept × Concept))
    (hA : ∀ p ∈ K, mayHold g p.1 = true → p ∈ A) (h : checkGCIs R g A = true) : checkGCIs R g K = true := by
  unfold checkGCIs at h ⊢
  simp only [List.all_eq_true] at h ⊢
  intro i hi p hp
  cases hm : mayHold g p.1
  · simp [holds_of_mayHold R g p.1 i hm]
  · exact h i hi p (hA p hp hm)

theorem checkDefs_of_cover (R : RBox) (g : Graph) (B K : List (String × Concept))
    (hB : ∀ p ∈ K, (mayHold g (.atom p.1) || mayHold g p.2) = true → p ∈ B)
    (h : checkDefs R g B = true) : checkDefs R g K = true := by
  unfold checkDefs at h ⊢
  simp only [List.all_eq_true] at h ⊢
  intro i hi p hp
  cases hm : (mayHold g (.atom p.1) || mayHold g p.2)
  · simp only [Bool.or_eq_false_iff] at hm
    simp [holds_of_mayHold R g _ i hm.1, holds_of_mayHold R g _ i hm.2]
  · exact h i hi p (hB p hp hm)

/-- `check` on an already filtered knowledge base -/
def checkOn (K' : KB) (g : Graph) : Bool :=
  if g.n < 8 then referenceCheck K' g else
  indexedCheck { K' with gcis := K'.gcis.filter fun p => !isNomGCI p } g &&
    assertsRef K'.rbox g (K'.gcis.filter isNomGCI)

theorem checkOn_eq (K' : KB) (g : Graph) : checkOn K' g = referenceCheck K' g := by
  simp only [checkOn]
  split
  · rfl
  · rw [indexedCheck_eq]
    simp only [referenceCheck]
    rw [checkGCIs_split _ g K'.gcis isNomGCI]
    simp only [Bool.and_comm, Bool.and_left_comm]

theorem referenceCheck_of_cover (K : KB) (g : Graph) (A : List (Concept × Concept))
    (B : List (String × Concept))
    (hA : ∀ p ∈ K.gcis, mayHold g p.1 = true → p ∈ A)
    (hB : ∀ p ∈ K.defs, (mayHold g (.atom p.1) || mayHold g p.2) = true → p ∈ B)
    (h : referenceCheck { K with gcis := A, defs := B } g = true) : referenceCheck K g = true := by
  simp only [referenceCheck, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, hg⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨⟨checkDefs_of_cover _ g B _ hB hd, checkGCIs_of_cover _ g A _ hA hg⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩

/-- `check` with the relevant axioms read through the index of the knowledge base (v0.44) -/
def checkIdx (K : KB) (ix : RelIdx K) (g : Graph) : Bool := checkOn (ix.relevant g) g

/-- What a caller with an index needs: a true answer is a true answer of `check`, so `check_sound` applies -/
theorem checkIdx_sound (K : KB) (ix : RelIdx K) (g : Graph) (h : checkIdx K ix g = true) :
    check K g = true := by
  rw [check_eq]
  unfold checkIdx at h
  rw [checkOn_eq] at h
  refine referenceCheck_of_cover K g _ _ ?_ ?_ h
  · intro p hp hm
    have hc := ix.gciCover g p hp hm
    have hf : mayHoldS (labelSet g) p.1 = true := by rw [mayHoldS_eq]; exact hm
    simp only [RelIdx.relevant, List.mem_append, List.mem_filter]
    rcases hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr ⟨hc, hf⟩
  · intro p hp hm
    have hc := ix.defCover g p hp hm
    simp only [RelIdx.relevant, List.mem_append, List.mem_filter]
    rcases hc with hc | ⟨hc, hn⟩
    · exact Or.inl hc
    · refine Or.inr ⟨hc, ?_⟩
      simp only [Bool.or_eq_true] at hm
      rcases hm with hm | hm
      · rw [← mayHoldS_eq g] at hm
        have e : mayHoldS (labelSet g) (.atom p.1) = (labelSet g).contains p.1 := rfl
        rw [e, hn] at hm; cases hm
      · simp [hn, mayHoldS_eq g p.2, hm]

end Graph

end Dali
