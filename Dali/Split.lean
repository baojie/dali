import Dali.KB

/-!
# Setting the ABox aside (v0.28)

HermiT and Pellet classify the names of a consistent knowledge base against its TBox alone when
the TBox has no nominals: the assertions do not change the subsumptions. This file proves it for
Dali's semantics, so that classification can use the TBox's models as counter-models.

The argument is the disjoint union of a model I of K with a model J of the TBox. Concepts keep
their meaning on I's side (`sem_inl`), and on J's side as long as they mention no nominal and no
data range (`Concept.isLocal`, `sem_inr`): nominals live on I's side, and J's elements carry no data
value, so that different elements still stand for different values. Both are instances of one
lemma about embeddings whose image is closed under role successors (`sem_emb`).
-/

namespace Dali
open Concept

/-- No nominal and no data range occurs in the concept -/
def Concept.isLocal : Concept → Bool
  | top | bot | atom _ | self _ => true
  | nom _ | data _ => false
  | neg c | ex _ c | all _ c | atLeast _ _ c | atMost _ _ c => c.isLocal
  | and c d | or c d => c.isLocal && d.isLocal

/-- No nominal occurs in the concept -/
def Concept.nomFree : Concept → Bool
  | top | bot | atom _ | self _ | data _ => true
  | nom _ => false
  | neg c | ex _ c | all _ c | atLeast _ _ c | atMost _ _ c => c.nomFree
  | and c d | or c d => c.nomFree && d.nomFree

/-- No data range occurs in the concept -/
def Concept.dataFree : Concept → Bool
  | top | bot | atom _ | self _ | nom _ => true
  | data _ => false
  | neg c | ex _ c | all _ c | atLeast _ _ c | atMost _ _ c => c.dataFree
  | and c d | or c d => c.dataFree && d.dataFree

theorem Concept.isLocal_eq (c : Concept) : c.isLocal = (c.nomFree && c.dataFree) := by
  induction c <;> simp_all [isLocal, nomFree, dataFree, Bool.and_assoc, Bool.and_left_comm]

/-- An injective map from I into U that preserves names and roles, and whose image contains every
role successor of its elements -/
structure Emb (I U : Interp) where
  f : I.Δ → U.Δ
  inj : ∀ x y, f x = f y → x = y
  conc : ∀ a x, U.conc a (f x) ↔ I.conc a x
  role : ∀ r x y, U.role r (f x) (f y) ↔ I.role r x y
  closed : ∀ r x y, U.role r (f x) y → ∃ z, y = f z

/-- The embedding also preserves nominals and data values -/
def Emb.Full {I U : Interp} (e : Emb I U) : Prop :=
  (∀ a x, U.nm a (e.f x) ↔ I.nm a x) ∧ ∀ x, U.val (e.f x) = I.val x

theorem map_of_forall {α β : Type} (f : α → β) :
    ∀ l : List β, (∀ y ∈ l, ∃ z, y = f z) → ∃ l' : List α, l = l'.map f
  | [], _ => ⟨[], rfl⟩
  | y :: l, h => by
    obtain ⟨z, rfl⟩ := h y (List.mem_cons_self ..)
    obtain ⟨l', rfl⟩ := map_of_forall f l fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨z :: l', rfl⟩

theorem nodup_map_of_inj {α β : Type} {f : α → β} (inj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj inj h.2⟩
    obtain ⟨z, hz, he⟩ := List.mem_map.1 hm
    exact h.1 (inj _ _ he ▸ hz)

theorem nodup_of_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun hm => h.1 (List.mem_map_of_mem hm), nodup_of_map h.2⟩

theorem sem_emb' {I U : Interp} (e : Emb I U) :
    ∀ (c : Concept), ((∀ a x, U.nm a (e.f x) ↔ I.nm a x) ∨ c.nomFree = true) →
      ((∀ x, U.val (e.f x) = I.val x) ∨ c.dataFree = true) → ∀ x, (c.sem U (e.f x) ↔ c.sem I x)
  | .top, _, _, _ => Iff.rfl
  | .bot, _, _, _ => Iff.rfl
  | .atom a, _, _, x => e.conc a x
  | .neg c, h, hv, x => by
    simp only [sem]; rw [sem_emb' e c (by simpa [nomFree] using h) (by simpa [dataFree] using hv) x]
  | .and c d, h, hv, x => by
    simp only [sem]
    rw [sem_emb' e c (h.imp_right fun h => by simp_all [nomFree]) (hv.imp_right fun h => by simp_all [dataFree]) x,
      sem_emb' e d (h.imp_right fun h => by simp_all [nomFree]) (hv.imp_right fun h => by simp_all [dataFree]) x]
  | .or c d, h, hv, x => by
    simp only [sem]
    rw [sem_emb' e c (h.imp_right fun h => by simp_all [nomFree]) (hv.imp_right fun h => by simp_all [dataFree]) x,
      sem_emb' e d (h.imp_right fun h => by simp_all [nomFree]) (hv.imp_right fun h => by simp_all [dataFree]) x]
  | .ex r c, h, hv, x => by
    have ih := sem_emb' e c (by simpa [nomFree] using h) (by simpa [dataFree] using hv)
    simp only [sem]
    constructor
    · rintro ⟨y, hr, hy⟩
      obtain ⟨z, rfl⟩ := e.closed r x y hr
      exact ⟨z, (e.role r x z).1 hr, (ih z).1 hy⟩
    · rintro ⟨z, hr, hz⟩
      exact ⟨e.f z, (e.role r x z).2 hr, (ih z).2 hz⟩
  | .all r c, h, hv, x => by
    have ih := sem_emb' e c (by simpa [nomFree] using h) (by simpa [dataFree] using hv)
    simp only [sem]
    constructor
    · intro hy z hr
      exact (ih z).1 (hy _ ((e.role r x z).2 hr))
    · intro hz y hr
      obtain ⟨z, rfl⟩ := e.closed r x y hr
      exact (ih z).2 (hz z ((e.role r x z).1 hr))
  | .atLeast n r c, h, hv, x => by
    have ih := sem_emb' e c (by simpa [nomFree] using h) (by simpa [dataFree] using hv)
    simp only [sem]
    constructor
    · rintro ⟨l, hnd, hn, hl⟩
      obtain ⟨l', rfl⟩ := map_of_forall e.f l fun y hy => e.closed r x y (hl y hy).1
      refine ⟨l', nodup_of_map hnd, by simpa using hn, fun z hz => ?_⟩
      have := hl (e.f z) (List.mem_map_of_mem hz)
      exact ⟨(e.role r x z).1 this.1, (ih z).1 this.2⟩
    · rintro ⟨l', hnd, hn, hl⟩
      refine ⟨l'.map e.f, nodup_map_of_inj e.inj hnd, by simpa using hn, fun y hy => ?_⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact ⟨(e.role r x z).2 (hl z hz).1, (ih z).2 (hl z hz).2⟩
  | .atMost n r c, h, hv, x => by
    have ih := sem_emb' e c (by simpa [nomFree] using h) (by simpa [dataFree] using hv)
    simp only [sem]
    constructor
    · intro hU l' hnd hl
      have := hU (l'.map e.f) (nodup_map_of_inj e.inj hnd) fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact ⟨(e.role r x z).2 (hl z hz).1, (ih z).2 (hl z hz).2⟩
      simpa using this
    · intro hI l hnd hl
      obtain ⟨l', rfl⟩ := map_of_forall e.f l fun y hy => e.closed r x y (hl y hy).1
      have := hI l' (nodup_of_map hnd) fun z hz => by
        have := hl (e.f z) (List.mem_map_of_mem hz)
        exact ⟨(e.role r x z).1 this.1, (ih z).1 this.2⟩
      simpa using this
  | .nom a, h, _, x => by
    rcases h with h | h
    · exact h a x
    · simp [nomFree] at h
  | .self r, _, _, x => e.role r x x
  | .data a, _, hv, x => by
    rcases hv with hv | hv
    · simp only [sem]; rw [hv x]
    · simp [dataFree] at hv

theorem sem_emb {I U : Interp} (e : Emb I U) (c : Concept) (h : e.Full ∨ c.isLocal = true) (x : I.Δ) :
    c.sem U (e.f x) ↔ c.sem I x :=
  sem_emb' e c (h.imp (·.1) fun h => by simp_all [Concept.isLocal_eq])
    (h.imp (·.2) fun h => by simp_all [Concept.isLocal_eq]) x

/-- The disjoint union of I and J. Nominals and data values are I's -/
def Interp.dsum (I J : Interp) : Interp where
  Δ := I.Δ ⊕ J.Δ
  conc a := Sum.elim (I.conc a) (J.conc a)
  role r x y := match x, y with
    | .inl x, .inl y => I.role r x y
    | .inr x, .inr y => J.role r x y
    | _, _ => False
  nm a := Sum.elim (I.nm a) fun _ => False
  val := Sum.elim I.val fun _ => none

def Emb.inl (I J : Interp) : Emb I (I.dsum J) where
  f := Sum.inl
  inj _ _ h := Sum.inl.inj h
  conc _ _ := Iff.rfl
  role _ _ _ := Iff.rfl
  closed r x y h := by
    cases y with
    | inl z => exact ⟨z, rfl⟩
    | inr z => exact h.elim

def Emb.inr (I J : Interp) : Emb J (I.dsum J) where
  f := Sum.inr
  inj _ _ h := Sum.inr.inj h
  conc _ _ := Iff.rfl
  role _ _ _ := Iff.rfl
  closed r x y h := by
    cases y with
    | inl z => exact h.elim
    | inr z => exact ⟨z, rfl⟩

theorem Emb.inl_full (I J : Interp) : (Emb.inl I J).Full := ⟨fun _ _ => Iff.rfl, fun _ => rfl⟩

theorem sem_inl (I J : Interp) (c : Concept) (x : I.Δ) :
    c.sem (I.dsum J) (.inl x) ↔ c.sem I x :=
  sem_emb (Emb.inl I J) c (.inl (Emb.inl_full I J)) x

theorem sem_inr (I J : Interp) {c : Concept} (hc : c.isLocal = true) (x : J.Δ) :
    c.sem (I.dsum J) (.inr x) ↔ c.sem J x :=
  sem_emb (Emb.inr I J) c (.inr hc) x

/-- A J without data values keeps data ranges too -/
theorem sem_inr_valueless (I J : Interp) (hJ : ∀ x, J.val x = none) {c : Concept} (hc : c.nomFree = true)
    (x : J.Δ) : c.sem (I.dsum J) (.inr x) ↔ c.sem J x :=
  sem_emb' (Emb.inr I J) c (.inr hc) (.inl fun x => (hJ x).symm) x

theorem path_inl (I J : Interp) : ∀ (rs : List Role) (x : I.Δ) (y : (I.dsum J).Δ),
    KB.Path (I.dsum J).role rs (.inl x) y → ∃ y', y = .inl y' ∧ KB.Path I.role rs x y'
  | [], _, _, h => ⟨_, h.symm, rfl⟩
  | r :: rs, x, y, ⟨z, hr, hp⟩ => by
    cases z with
    | inr z => exact hr.elim
    | inl z =>
      obtain ⟨y', rfl, hp'⟩ := path_inl I J rs z y hp
      exact ⟨y', rfl, z, hr, hp'⟩

theorem path_inr (I J : Interp) : ∀ (rs : List Role) (x : J.Δ) (y : (I.dsum J).Δ),
    KB.Path (I.dsum J).role rs (.inr x) y → ∃ y', y = .inr y' ∧ KB.Path J.role rs x y'
  | [], _, _, h => ⟨_, h.symm, rfl⟩
  | r :: rs, x, y, ⟨z, hr, hp⟩ => by
    cases z with
    | inl z => exact hr.elim
    | inr z =>
      obtain ⟨y', rfl, hp'⟩ := path_inr I J rs z y hp
      exact ⟨y', rfl, z, hr, hp'⟩

theorem rbox_dsum {I J : Interp} {R : RBox} (hI : KB.ModelsRBox I R) (hJ : KB.ModelsRBox J R) :
    KB.ModelsRBox (I.dsum J) R := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := hI
  obtain ⟨j1, j2, j3, j4, j5⟩ := hJ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp x y h
    cases x <;> cases y
    · exact i1 p hp _ _ h
    · exact h.elim
    · exact h.elim
    · exact j1 p hp _ _ h
  · intro t ht x y z h1 h2
    cases x <;> cases y <;> cases z
    all_goals first
      | exact i2 t ht _ _ _ h1 h2
      | exact j2 t ht _ _ _ h1 h2
      | exact h1.elim
      | exact h2.elim
  · intro p hp x y
    cases x <;> cases y
    · exact i3 p hp _ _
    · exact Iff.rfl
    · exact Iff.rfl
    · exact j3 p hp _ _
  · intro p hp x y h
    cases x with
    | inl x =>
      obtain ⟨y', rfl, h'⟩ := path_inl I J p.1 x y h
      exact i4 p hp _ _ h'
    | inr x =>
      obtain ⟨y', rfl, h'⟩ := path_inr I J p.1 x y h
      exact j4 p hp _ _ h'
  · intro p hp x y h
    cases x <;> cases y
    · exact i5 p hp _ _ h
    · exact h.elim
    · exact h.elim
    · exact j5 p hp _ _ h

/-- What a split needs of K and of the TBox gs: every inclusion of K is an assertion {a} ⊑ C or
belongs to gs with both sides local, and every definition is local -/
def KB.SplitOK (K : KB) (gs : List (Concept × Concept)) : Prop :=
  (∀ p ∈ K.gcis, (∃ a, p.1 = .nom a) ∨ (p ∈ gs ∧ p.1.isLocal = true ∧ p.2.isLocal = true)) ∧
  ∀ p ∈ K.defs, p.2.isLocal = true

theorem models_dsum {K : KB} {gs : List (Concept × Concept)} (hs : K.SplitOK gs) {I J : Interp}
    (hI : K.Models I) (hJ : ({ K with gcis := gs } : KB).Models J) : K.Models (I.dsum J) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := hI
  obtain ⟨j1, j2, j3, _, _⟩ := hJ
  refine ⟨?_, ?_, rbox_dsum i3 j3, ?_, ?_⟩
  · intro p hp x
    cases x with
    | inl x => exact (i1 p hp x).trans (sem_inl I J p.2 x).symm
    | inr x => exact (j1 p hp x).trans (sem_inr I J (hs.2 p hp) x).symm
  · intro p hp x hx
    cases x with
    | inl x => exact (sem_inl I J p.2 x).2 (i2 p hp x ((sem_inl I J p.1 x).1 hx))
    | inr x =>
      rcases hs.1 p hp with ⟨a, ha⟩ | ⟨hg, h1, h2⟩
      · rw [ha] at hx; exact hx.elim
      · exact (sem_inr I J h2 x).2 (j2 p hg x ((sem_inr I J h1 x).1 hx))
  · intro a
    obtain ⟨x, hx, hu⟩ := i4 a
    refine ⟨.inl x, hx, fun y hy => ?_⟩
    cases y with
    | inl y => exact congrArg Sum.inl (hu y hy)
    | inr y => exact hy.elim
  · intro x y v hx hy
    cases x with
    | inr x => exact absurd hx (by simp [Interp.dsum])
    | inl x =>
      cases y with
      | inr y => exact absurd hy (by simp [Interp.dsum])
      | inl y => exact congrArg Sum.inl (i5 x y v hx hy)

/-- The split with data ranges in the TBox (v0.59): no nominal in the TBox and the definitions -/
def KB.SplitData (K : KB) (gs : List (Concept × Concept)) : Prop :=
  (∀ p ∈ K.gcis, (∃ a, p.1 = .nom a) ∨ (p ∈ gs ∧ p.1.nomFree = true ∧ p.2.nomFree = true)) ∧
  ∀ p ∈ K.defs, p.2.nomFree = true

theorem models_dsum_valueless {K : KB} {gs : List (Concept × Concept)} (hs : K.SplitData gs) {I J : Interp}
    (hI : K.Models I) (hJ : ({ K with gcis := gs } : KB).Models J) (hv : ∀ x, J.val x = none) :
    K.Models (I.dsum J) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := hI
  obtain ⟨j1, j2, j3, _, _⟩ := hJ
  refine ⟨?_, ?_, rbox_dsum i3 j3, ?_, ?_⟩
  · intro p hp x
    cases x with
    | inl x => exact (i1 p hp x).trans (sem_inl I J p.2 x).symm
    | inr x => exact (j1 p hp x).trans (sem_inr_valueless I J hv (hs.2 p hp) x).symm
  · intro p hp x hx
    cases x with
    | inl x => exact (sem_inl I J p.2 x).2 (i2 p hp x ((sem_inl I J p.1 x).1 hx))
    | inr x =>
      rcases hs.1 p hp with ⟨a, ha⟩ | ⟨hg, h1, h2⟩
      · rw [ha] at hx; exact hx.elim
      · exact (sem_inr_valueless I J hv h2 x).2 (j2 p hg x ((sem_inr_valueless I J hv h1 x).1 hx))
  · intro a
    obtain ⟨x, hx, hu⟩ := i4 a
    refine ⟨.inl x, hx, fun y hy => ?_⟩
    cases y with
    | inl y => exact congrArg Sum.inl (hu y hy)
    | inr y => exact hy.elim
  · intro x y v hx hy
    cases x with
    | inr x => exact absurd hx (by simp [Interp.dsum])
    | inl x =>
      cases y with
      | inr y => exact absurd hy (by simp [Interp.dsum])
      | inl y => exact congrArg Sum.inl (i5 x y v hx hy)

/-- Once K is consistent, a counter-model of the TBox without data values refutes c ⊑ d in K -/
theorem KB.not_sub_of_valueless {K : KB} {gs : List (Concept × Concept)} (hs : K.SplitData gs)
    (hK : K.Sat .top) {c d : Concept} (hc : c.nomFree = true) (hd : d.nomFree = true) {J : Interp}
    (hJ : ({ K with gcis := gs } : KB).Models J) (hv : ∀ x, J.val x = none) {x : J.Δ} (hx : c.sem J x)
    (hn : ¬ d.sem J x) : ¬ K.Sub c d := by
  intro hsub
  obtain ⟨I, hI, _⟩ := hK
  have := hsub _ (models_dsum_valueless hs hI hJ hv) (.inr x) ((sem_inr_valueless I J hv hc x).2 hx)
  exact hn ((sem_inr_valueless I J hv hd x).1 this)

/-- Once K is consistent, a counter-model of c ⊑ d from the TBox refutes it in K -/
theorem KB.not_sub_of_split {K : KB} {gs : List (Concept × Concept)} (hs : K.SplitOK gs)
    (hK : K.Sat .top) {c d : Concept} (hc : c.isLocal = true) (hd : d.isLocal = true)
    (h : ¬ ({ K with gcis := gs } : KB).Sub c d) : ¬ K.Sub c d := by
  intro hsub
  apply h
  intro J hJ x hx
  obtain ⟨I, hI, _⟩ := hK
  have := hsub _ (models_dsum hs hI hJ) (.inr x) ((sem_inr I J hc x).2 hx)
  exact (sem_inr I J hd x).1 this

/-- Likewise, a satisfiable local concept of the TBox is satisfiable in K -/
theorem KB.sat_of_split {K : KB} {gs : List (Concept × Concept)} (hs : K.SplitOK gs)
    (hK : K.Sat .top) {c : Concept} (hc : c.isLocal = true)
    (h : ({ K with gcis := gs } : KB).Sat c) : K.Sat c := by
  obtain ⟨J, hJ, x, hx⟩ := h
  obtain ⟨I, hI, _⟩ := hK
  exact ⟨_, models_dsum hs hI hJ, .inr x, (sem_inr I J hc x).2 hx⟩

end Dali

namespace Dali

def isAssertion (p : Concept × Concept) : Bool := match p.1 with | .nom _ => true | _ => false

/-- The TBox of K: every inclusion that is not an assertion {a} ⊑ C -/
def KB.tboxPart (K : KB) : List (Concept × Concept) := K.gcis.filter fun p => !isAssertion p

/-- Decides `K.SplitOK K.tboxPart` -/
def KB.splitOKB (K : KB) : Bool :=
  K.tboxPart.all (fun p => p.1.isLocal && p.2.isLocal) && K.defs.all (·.2.isLocal)

/-- Decides `K.SplitData K.tboxPart` -/
def KB.splitDataB (K : KB) : Bool :=
  K.tboxPart.all (fun p => p.1.nomFree && p.2.nomFree) && K.defs.all (·.2.nomFree)

/-- Dropping axioms keeps every model, so what follows from fewer axioms still follows -/
theorem KB.sub_of_gcis {K : KB} {gs : List (Concept × Concept)} (hs : ∀ p ∈ gs, p ∈ K.gcis)
    {c d : Concept} (h : ({ K with gcis := gs } : KB).Sub c d) : K.Sub c d := by
  intro I hI x hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI
  exact h I ⟨h1, fun p hp => h2 p (hs p hp), h3, h4, h5⟩ x hc

/-- Dropping axioms keeps every model, so what is unsatisfiable with fewer axioms stays so -/
theorem KB.unsat_of_gcis {K : KB} {gs : List (Concept × Concept)} (hs : ∀ p ∈ gs, p ∈ K.gcis)
    {c : Concept} (h : ¬ ({ K with gcis := gs } : KB).Sat c) : ¬ K.Sat c := by
  rintro ⟨I, ⟨h1, h2, h3, h4, h5⟩, x, hc⟩
  exact h ⟨I, ⟨h1, fun p hp => h2 p (hs p hp), h3, h4, h5⟩, x, hc⟩

theorem KB.tboxPart_sub (K : KB) : ∀ p ∈ K.tboxPart, p ∈ K.gcis := fun _ hp => (List.mem_filter.1 hp).1

theorem KB.splitOK_of {K : KB} (h : K.splitOKB = true) : K.SplitOK K.tboxPart := by
  simp only [splitOKB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun p hp => ?_, h.2⟩
  cases ha : isAssertion p
  · have hm : p ∈ K.tboxPart := List.mem_filter.2 ⟨hp, by simp [ha]⟩
    exact .inr ⟨hm, h.1 p hm |> fun h => h.1, h.1 p hm |> fun h => h.2⟩
  · left
    unfold isAssertion at ha
    split at ha
    · next a h' => exact ⟨a, h'⟩
    · exact Bool.noConfusion ha

theorem KB.splitData_of {K : KB} (h : K.splitDataB = true) : K.SplitData K.tboxPart := by
  simp only [splitDataB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun p hp => ?_, h.2⟩
  cases ha : isAssertion p
  · have hm : p ∈ K.tboxPart := List.mem_filter.2 ⟨hp, by simp [ha]⟩
    exact .inr ⟨hm, h.1 p hm |> fun h => h.1, h.1 p hm |> fun h => h.2⟩
  · left
    unfold isAssertion at ha
    split at ha
    · next a h' => exact ⟨a, h'⟩
    · exact Bool.noConfusion ha

end Dali
