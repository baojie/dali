import Dali.SH

/-!
# Absorption (v0.6)

Up to v0.5 only GCIs whose left-hand side is an atom or a nominal were absorbed; every other GCI
C ⊑ D was internalized as nnf(¬C ⊔ D) on **every** node, and each such disjunction is a choice
point at every node. This file implements the Horrocks–Tobies absorption scheme (as in Pellet's
`absorbTerm`), which rewrites such GCIs so that they fire only where they can matter.

A GCI C ⊑ D is read as the set S = {C, ¬D}, meaning "no element belongs to all of S"
(`Absorb.Bad`). The set is then rewritten step by step, keeping that meaning:

- ⊥ ∈ S: the axiom is trivial; nothing is emitted.
- ⊤ ∈ S: drop it.
- {a} ∈ S: absorb into the nominal: {a} ⊑ ¬⊓(S∖{a}).
- A ∈ S, A primitive (no definition A ≡ C): absorb into the atom: A ⊑ ¬⊓(S∖{A}).
- A or ¬A with A ≡ C: unfold to C, resp. ¬C.
- C ⊓ D ∈ S: flatten.
- C ⊔ D ∈ S: split into S∖{C ⊔ D} ∪ {C} and S∖{C ⊔ D} ∪ {D} (a bounded number of times).
- ∃r.C ∈ S with a declared inverse s of r: **role absorption**: C ⊓ ∃s.⊓(S∖{∃r.C}) is just as
  unsatisfiable, so continue with that set; C typically contains an atom, and the result is
  A ⊑ ∀s.¬⊓(…), which fires only on A-nodes.
- ∃r.C or ≥n r.C ∈ S without such an inverse: **domain absorption**: ¬⊓S is added only to nodes
  that have an r-neighbor (an element without r-successors is not in ∃r.C anyway).
- Otherwise internalize ¬⊓S.

**Soundness needs one fact only: every emitted axiom holds in every model of the KB.** The proof
follows the same split as the tableau: a heuristic `pick` proposes the next move, and `absorbRun`
checks it, so `absorbRun_sound` holds for every `pick`. Which moves are made, and in which order,
affects only how well the tableau performs (and its completeness, which the model checker vouches
for), never soundness. "Satisfiable" answers are still checked against the original KB.
-/

namespace Dali
open Concept

/-- The bucket of a hash. Reduced as a machine word: `hash.toNat` is often a big number -/
def slot (h : UInt64) (n : Nat) : Nat := (h % n.toUInt64).toNat

/-- A shallow hash of atoms, negated atoms and nominals, the usual triggers -/
def Concept.key : Concept → UInt64
  | .atom a => a.hash
  | .neg (.atom a) => a.hash + 1
  | .nom a => a.hash + 2
  | _ => 0

/-- Facts, edges and inequalities that cannot hold together (v0.24): what a closed branch really used.
Nodes are numbered as in the completion graph where the conflict was found -/
structure NoGood where
  facts : List (Nat × Concept) := []
  edges : List (Nat × Role × Nat) := []
  neq : List (Nat × Nat) := []
  deriving Inhabited

/-- π puts all of it into the interpretation I -/
def NoGood.Real (I : Interp) (G : NoGood) (π : Nat → I.Δ) : Prop :=
  (∀ f ∈ G.facts, f.2.sem I (π f.1)) ∧ (∀ e ∈ G.edges, I.role e.2.1 (π e.1) (π e.2.2)) ∧
  (∀ p ∈ G.neq, π p.1 ≠ π p.2)

/-- An absorbed TBox, used by the completion-graph tableau instead of `KB.lazy` and `KB.tconc` -/
structure TB where
  /-- (t, e): whenever t (an atom, a negated atom or a nominal) is in a label, add e -/
  trig : List (Concept × Concept) := []
  /-- (r, e): every node with an r-neighbor gets e -/
  dom : List (Role × Concept) := []
  /-- Internalized: added to every node -/
  gci : List Concept := []
  /-- `trig` in buckets by `Concept.key` (v0.21), or empty -/
  tab : Array (List (Concept × Concept)) := #[]
  /-- Learned from conflicts (v0.24); an entry whose proof failed is `none` -/
  known : Array (Option NoGood) := #[]
  deriving Inhabited

namespace TB

/-- Every axiom of the absorbed TBox holds in I -/
def Sound (I : Interp) (T : TB) : Prop :=
  (∀ p ∈ T.trig, ∀ x, p.1.sem I x → p.2.sem I x) ∧
  (∀ p ∈ T.dom, ∀ x y, I.role p.1 x y → p.2.sem I x) ∧
  (∀ c ∈ T.gci, ∀ x, c.sem I x) ∧
  (∀ i : Nat, ∀ p ∈ (T.tab[i]?.getD [] : List (Concept × Concept)), ∀ x : I.Δ, p.1.sem I x → p.2.sem I x) ∧
  (∀ (k : Nat) (G : NoGood), T.known[k]? = some (some G) → ∀ π : Nat → I.Δ, ¬ G.Real I π)

/-- The entries that can have the trigger c -/
def bucket (T : TB) (c : Concept) : List (Concept × Concept) :=
  if T.tab.size = 0 then T.trig else T.tab[slot c.key T.tab.size]?.getD []

def lazy (T : TB) (c : Concept) : List Concept := ((T.bucket c).filter (·.1 == c)).map (·.2)

def domOf (T : TB) (r : Role) : List Concept := (T.dom.filter (·.1 == r)).map (·.2)

theorem lazy_sound {I : Interp} {T : TB} (hT : T.Sound I) {x : I.Δ} {c : Concept}
    (hc : c.sem I x) : ∀ e ∈ T.lazy c, e.sem I x := by
  intro e he
  simp only [lazy, List.mem_map, List.mem_filter, beq_iff_eq] at he
  obtain ⟨p, ⟨hp, rfl⟩, rfl⟩ := he
  simp only [bucket] at hp
  split at hp
  · exact hT.1 p hp x hc
  · exact hT.2.2.2.1 _ p hp x hc

theorem domOf_sound {I : Interp} {T : TB} (hT : T.Sound I) {x y : I.Δ} {r : Role}
    (hr : I.role r x y) : ∀ e ∈ T.domOf r, e.sem I x := by
  intro e he
  simp only [domOf, List.mem_map, List.mem_filter, beq_iff_eq] at he
  obtain ⟨p, ⟨hp, rfl⟩, rfl⟩ := he
  exact hT.2.1 p hp x y hr

theorem gci_sound {I : Interp} {T : TB} (hT : T.Sound I) (x : I.Δ) : ∀ e ∈ T.gci, e.sem I x :=
  fun e he => hT.2.2.1 e he x

def buckets (n : Nat) : List (Concept × Concept) → Array (List (Concept × Concept))
  | [] => Array.replicate n []
  | p :: l => (buckets n l).modify (slot p.1.key n) (p :: ·)

theorem mem_buckets {n : Nat} {p : Concept × Concept} :
    ∀ {l : List (Concept × Concept)} {i : Nat}, p ∈ (buckets n l)[i]?.getD [] → p ∈ l
  | [], i, h => by
    simp only [buckets, Array.getElem?_replicate] at h
    split at h <;> simp_all
  | q :: l, i, h => by
    simp only [buckets, Array.getElem?_modify] at h
    have ih := mem_buckets (n := n) (p := p) (l := l) (i := i)
    by_cases hi : slot q.1.key n = i
    · simp only [hi, ite_true] at h
      cases hb : (buckets n l)[i]? with
      | none => simp [hb] at h
      | some b =>
        simp only [hb, Option.map_some, Option.getD_some, List.mem_cons] at h
        rcases h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (by simpa [hb] using h))
    · simp only [hi, ite_false] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Build the index -/
def index (T : TB) : TB := { T with tab := buckets (T.trig.length + 1) T.trig }

theorem index_sound {I : Interp} {T : TB} (hT : T.Sound I) : T.index.Sound I :=
  ⟨hT.1, hT.2.1, hT.2.2.1, fun _ p hp => hT.1 p (mem_buckets hp), hT.2.2.2.2⟩

end TB

namespace Absorb

/-- The conjunction of a list -/
def conj : List Concept → Concept
  | [] => .top
  | [c] => c
  | c :: cs => .and c (conj cs)

theorem conj_sem (I : Interp) (x : I.Δ) : ∀ l, (conj l).sem I x ↔ ∀ c ∈ l, c.sem I x
  | [] => by simp [conj, sem]
  | [c] => by simp [conj]
  | c :: d :: cs => by
    simp only [conj, sem, List.mem_cons, forall_eq_or_imp]
    rw [conj_sem I x (d :: cs)]
    simp

/-- The NNF of ¬⊓S -/
def negConj (S : List Concept) : Concept := nnfP false (conj S)

theorem negConj_sem (I : Interp) (x : I.Δ) (S : List Concept) :
    (negConj S).sem I x ↔ ¬ ∀ c ∈ S, c.sem I x := by
  rw [negConj, nnfP_sem]; simp only [pol]; rw [conj_sem]; simp

/-- No element belongs to all concepts of S -/
def Bad (I : Interp) (S : List Concept) : Prop := ∀ x, ¬ ∀ c ∈ S, c.sem I x

/-- An absorbed axiom -/
inductive Item where
  | trig (t e : Concept)
  | dom (r : Role) (e : Concept)
  | gci (e : Concept)

def Item.isGci : Item → Bool | .gci _ => true | _ => false

def Item.Holds (I : Interp) : Item → Prop
  | .trig t e => ∀ x, t.sem I x → e.sem I x
  | .dom r e => ∀ x y, I.role r x y → e.sem I x
  | .gci e => ∀ x, e.sem I x

/-- A proposed move -/
inductive Move where
  /-- ⊥ ∈ S: emit nothing -/
  | stop
  /-- Emit t ⊑ ¬⊓(S∖{t}) -/
  | trig (t : Concept)
  /-- Emit "nodes with an r-neighbor get ¬⊓S" -/
  | dom (r : Role)
  /-- Emit ⊤ ⊑ ¬⊓S -/
  | gci
  /-- Replace t ∈ S by cs, where the conjunction of cs implies t (see `rwOk`) -/
  | rw (t : Concept) (cs : List Concept)
  /-- t = C ⊔ D ∈ S: continue with both halves -/
  | split (t : Concept)
  /-- t = ∃r.C ∈ S, and s(y, x) → r(x, y): continue with {C, ∃s.⊓(S∖{t})} -/
  | inv (t : Concept) (s : Role)

/-- When the conjunction of cs implies t (in every model of K) -/
def rwOk (K : KB) : Concept → List Concept → Bool
  | .top, [] => true
  | .and c d, [c', d'] => c == c' && d == d'
  | .atom a, [e] => K.defs.any fun p => p.1 == a && nnf p.2 == e
  | .neg (.atom a), [e] => K.defs.any fun p => p.1 == a && nnfP false p.2 == e
  | _, _ => false

/-- Check and execute the moves proposed by `pick` (whose first argument says whether a split is
still allowed). Out of fuel, or on a move that does not check, internalize. -/
def absorbRun (K : KB) (pick : Bool → List Concept → Move) : Nat → Nat → List Concept → List Item
  | 0, _, S => [.gci (negConj S)]
  | n+1, k, S => match pick (0 < k) S with
    | .stop => if S.contains .bot then [] else [.gci (negConj S)]
    | .trig t => if S.contains t then [.trig t (negConj (S.erase t))] else [.gci (negConj S)]
    | .dom r => [.dom r (negConj S)]
    | .gci => [.gci (negConj S)]
    | .rw t cs =>
      if S.contains t && rwOk K t cs then absorbRun K pick n k (cs ++ S.erase t)
      else [.gci (negConj S)]
    | .split t => match t, k with
      | .or c d, k+1 =>
        if S.contains (.or c d) then
          let l := absorbRun K pick n k (c :: S.erase (.or c d)) ++
            absorbRun K pick n k (d :: S.erase (.or c d))
          -- Keep the split only if both halves were absorbed. Internalized halves would turn one
          -- disjunction into several, and a clash that the single disjunction finds locally
          -- (e.g. X ⊔ (P ⊓ Q) with P ⊓ Q contradictory) could then be found only by trying
          -- combinations, which without backjumping is exponential.
          if l.any Item.isGci then [.gci (negConj S)] else l
        else [.gci (negConj S)]
      | _, _ => [.gci (negConj S)]
    | .inv t s => match t with
      | .ex r c =>
        if S.contains (.ex r c) && (upB K.rbox s).contains r then
          absorbRun K pick n k [c, .ex s (conj (S.erase (.ex r c)))]
        else [.gci (negConj S)]
      | _ => [.gci (negConj S)]

section Sound
variable {K : KB} {I : Interp}

theorem mem_cons_erase {S : List Concept} {t d : Concept} (h : d ∈ S) : d ∈ t :: S.erase t := by
  by_cases hd : d = t
  · exact hd ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hd).2 h)

theorem bad_erase {S : List Concept} {t : Concept} (hS : Bad I S) (x : I.Δ) (ht : t.sem I x) :
    (negConj (S.erase t)).sem I x := by
  rw [negConj_sem]
  intro hall
  refine hS x fun d hd => ?_
  rcases List.mem_cons.1 (mem_cons_erase (t := t) hd) with rfl | hd'
  · exact ht
  · exact hall d hd'

theorem rwOk_sound (hI : K.Models I) {t : Concept} {cs : List Concept} (h : rwOk K t cs = true)
    (x : I.Δ) (hcs : ∀ e ∈ cs, e.sem I x) : t.sem I x := by
  match t, cs, h with
  | .top, [], _ => trivial
  | .and c d, [c', d'], h =>
    simp only [rwOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hcs _ (by simp), hcs _ (by simp)⟩
  | .atom a, [e], h =>
    simp only [rwOk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨p, hp, rfl, rfl⟩ := h
    exact (hI.1 p hp x).2 ((nnf_sem I _ x).1 (hcs _ (by simp)))
  | .neg (.atom a), [e], h =>
    simp only [rwOk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨p, hp, rfl, rfl⟩ := h
    have := (nnfP_sem I p.2 false x).1 (hcs _ (by simp))
    simp only [pol] at this
    exact fun ha => this ((hI.1 p hp x).1 ha)

theorem bad_rw (hI : K.Models I) {S : List Concept} {t : Concept} {cs : List Concept}
    (hS : Bad I S) (_ht : t ∈ S) (h : rwOk K t cs = true) : Bad I (cs ++ S.erase t) := by
  intro x hall
  refine hS x fun d hd => ?_
  by_cases hdt : d = t
  · subst hdt
    exact rwOk_sound hI h x fun e he => hall e (List.mem_append_left _ he)
  · exact hall d (List.mem_append_right _ ((List.mem_erase_of_ne hdt).2 hd))

theorem bad_split {S : List Concept} {c d e : Concept} (hS : Bad I S) (_ht : Concept.or c d ∈ S)
    (he : ∀ x, e.sem I x → (Concept.or c d).sem I x) : Bad I (e :: S.erase (.or c d)) := by
  intro x hall
  refine hS x fun f hf => ?_
  by_cases hft : f = .or c d
  · subst hft; exact he x (hall e List.mem_cons_self)
  · exact hall f (List.mem_cons_of_mem _ ((List.mem_erase_of_ne hft).2 hf))

theorem bad_inv (hI : K.Models I) {S : List Concept} {r s : Role} {c : Concept} (hS : Bad I S)
    (_ht : Concept.ex r c ∈ S) (hrs : r ∈ upB K.rbox s) :
    Bad I [c, .ex s (conj (S.erase (.ex r c)))] := by
  intro y hall
  have hc := hall c (by simp)
  obtain ⟨x, hyx, hx⟩ := hall (.ex s (conj (S.erase (.ex r c)))) (by simp)
  rw [conj_sem] at hx
  have hxy : I.role r x y := upB_sound hI.2.2.1 hrs y x hyx
  refine hS x fun d hd => ?_
  rcases List.mem_cons.1 (mem_cons_erase (t := .ex r c) hd) with rfl | hd'
  · exact ⟨y, hxy, hc⟩
  · exact hx d hd'

theorem gci_of_bad {S : List Concept} (hS : Bad I S) : (Item.gci (negConj S)).Holds I :=
  fun x => (negConj_sem I x S).2 (hS x)

/-- Every axiom emitted by `absorbRun` holds in every model of K; this holds for every `pick` -/
theorem absorbRun_sound (hI : K.Models I) (pick : Bool → List Concept → Move) :
    ∀ n k S, Bad I S → ∀ it ∈ absorbRun K pick n k S, it.Holds I := by
  intro n
  induction n with
  | zero => intro k S hS it hit; simp only [absorbRun, List.mem_singleton] at hit; subst hit; exact gci_of_bad hS
  | succ n ih =>
    intro k S hS it hit
    have hg : it = .gci (negConj S) → it.Holds I := fun h => h ▸ gci_of_bad hS
    simp only [absorbRun] at hit
    split at hit
    · split at hit
      · simp at hit
      · simp only [List.mem_singleton] at hit; exact hg hit
    · rename_i t _
      split at hit
      · rename_i hc
        simp only [List.mem_singleton] at hit; subst hit
        exact fun x hx => bad_erase hS x hx
      · simp only [List.mem_singleton] at hit; exact hg hit
    · simp only [List.mem_singleton] at hit; subst hit
      exact fun x _ _ => (negConj_sem I x S).2 (hS x)
    · simp only [List.mem_singleton] at hit; exact hg hit
    · rename_i t cs _
      split at hit
      · rename_i h
        simp only [Bool.and_eq_true, List.contains_iff_mem] at h
        exact ih k _ (bad_rw hI hS h.1 h.2) it hit
      · simp only [List.mem_singleton] at hit; exact hg hit
    · split at hit
      · rename_i c d k' _
        split at hit
        · rename_i h
          simp only [List.contains_iff_mem] at h
          split at hit
          · simp only [List.mem_singleton] at hit; exact hg hit
          rcases List.mem_append.1 hit with hit | hit
          · exact ih k' _ (bad_split hS h fun x hx => .inl hx) it hit
          · exact ih k' _ (bad_split hS h fun x hx => .inr hx) it hit
        · simp only [List.mem_singleton] at hit; exact hg hit
      · simp only [List.mem_singleton] at hit; exact hg hit
    · split at hit
      · rename_i s r c
        split at hit
        · rename_i h
          simp only [Bool.and_eq_true, List.contains_iff_mem] at h
          exact ih k _ (bad_inv hI hS h.1 h.2) it hit
        · simp only [List.mem_singleton] at hit; exact hg hit
      · simp only [List.mem_singleton] at hit; exact hg hit

end Sound

/-! ## The heuristic (no proof needed) -/

def isPrimAtom (K : KB) : Concept → Bool
  | .atom a => !K.defs.any (·.1 == a)
  | _ => false

def isDefAtom (K : KB) : Concept → Bool
  | .atom a => K.defs.any (·.1 == a)
  | _ => false

/-- Does absorbing C (as a member of a set) end in a trigger? A cheap syntactic test -/
def hasTrigger (K : KB) : Concept → Bool
  | .atom a => isPrimAtom K (.atom a)
  | .nom _ => true
  | .and c d => hasTrigger K c || hasTrigger K d
  | _ => false

/-- The move order follows Pellet's `absorbTerm` -/
def pick (K : KB) (canSplit : Bool) (S : List Concept) : Move :=
  let first (f : Concept → Option Move) : Option Move := S.findSome? f
  let defOf (a : String) : Option Concept := (K.defs.find? (·.1 == a)).map (·.2)
  let inverses : List Role := K.rbox.inv.flatMap fun p => [p.1, p.2]
  (if S.contains .bot then some Move.stop else none) <|>
  (if S.contains .top then some (Move.rw .top []) else none) <|>
  first (fun | .nom a => some (.trig (.nom a)) | _ => none) <|>
  first (fun c => if isPrimAtom K c then some (.trig c) else none) <|>
  first (fun
    | .atom a => (defOf a).map fun d => .rw (.atom a) [nnf d]
    | .neg (.atom a) => (defOf a).map fun d => .rw (.neg (.atom a)) [nnfP false d]
    | _ => none) <|>
  first (fun | .and c d => some (.rw (.and c d) [c, d]) | _ => none) <|>
  (if canSplit then first (fun | .or c d => some (.split (.or c d)) | _ => none) else none) <|>
  first (fun
    | .ex r c =>
      if hasTrigger K c then
        -- s must be exactly r⁻ (r ∈ upB s alone would allow a proper subrole of r⁻, which is
        -- sound but loses the r-edges that do not come from that subrole)
        (inverses.find? fun s => (upB K.rbox s).contains r && (upB K.rbox r).contains s).map
          (.inv (.ex r c))
      else none
    | _ => none) <|>
  first (fun | .ex r _ => some (.dom r) | .atLeast (_+1) r _ => some (.dom r) | _ => none) |>.getD .gci

/-- Fuel per GCI: rewriting steps, and splits along one path -/
def absFuel : Nat := 64
def absSplits : Nat := 4

end Absorb

open Absorb in
/-- The absorbed TBox of a knowledge base. Definitions, and GCIs whose left-hand side is an atom
or a nominal, are absorbed exactly as before (v0.2–v0.5); every other GCI, and every GCI whose
left-hand side is a defined name, goes through `absorbRun`. -/
def KB.absorb (K : KB) : TB :=
  -- A GCI A ⊑ D with A defined (A ≡ C) also goes through `absorbRun`, which unfolds A: lazy
  -- unfolding adds D when A is in a label, but A need not be in the label of a node where C holds
  let items := (K.gcis.filter fun p => !p.1.isAtom || isDefAtom K p.1).flatMap fun p =>
    absorbRun K (pick K) absFuel absSplits [nnf p.1, nnfP false p.2]
  { trig := (K.gcis.filter (·.1.isAtom)).map (fun p => (p.1, nnf p.2)) ++
      K.defs.map (fun p => (.atom p.1, nnf p.2)) ++
      K.defs.map (fun p => (.neg (.atom p.1), nnfP false p.2)) ++
      (items.filterMap fun | .trig t e => some (t, e) | _ => none).eraseDups
    dom := (items.filterMap fun | .dom r e => some (r, e) | _ => none).eraseDups
    gci := (items.filterMap fun | .gci e => some e | _ => none).eraseDups }

open Absorb in
theorem KB.absorb_sound {K : KB} {I : Interp} (hI : K.Models I) : K.absorb.Sound I := by
  have hit : ∀ it ∈ (K.gcis.filter fun p => !p.1.isAtom || isDefAtom K p.1).flatMap (fun p =>
      absorbRun K (pick K) absFuel absSplits [nnf p.1, nnfP false p.2]), it.Holds I := by
    intro it h
    simp only [List.mem_flatMap, List.mem_filter] at h
    obtain ⟨p, ⟨hp, _⟩, h⟩ := h
    refine absorbRun_sound hI _ _ _ _ ?_ it h
    intro x hall
    have h1 := (nnf_sem I p.1 x).1 (hall _ (by simp))
    have h2 := (nnfP_sem I p.2 false x).1 (hall _ (by simp))
    exact h2 (hI.2.1 p hp x h1)
  refine ⟨?_, ?_, ?_, by simp [KB.absorb]⟩
  · intro q hq x hx
    simp only [KB.absorb, List.mem_append, List.mem_map, List.mem_filter, List.mem_eraseDups,
      List.mem_filterMap] at hq
    rcases hq with ((⟨p, ⟨hp, _⟩, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨it, hm, he⟩
    · exact (nnf_sem I _ x).2 (hI.2.1 p hp x hx)
    · exact (nnf_sem I _ x).2 ((hI.1 p hp x).1 hx)
    · have := nnfP_sem I p.2 false x
      simp only [pol] at this
      exact this.2 fun h => hx ((hI.1 p hp x).2 h)
    · cases it <;> simp at he
      obtain ⟨rfl, rfl⟩ := he
      exact hit _ hm x hx
  · intro q hq x y hxy
    simp only [KB.absorb, List.mem_eraseDups, List.mem_filterMap] at hq
    obtain ⟨it, hm, he⟩ := hq
    cases it <;> simp at he
    obtain ⟨rfl, rfl⟩ := he
    exact hit _ hm x y hxy
  · intro c hc x
    simp only [KB.absorb, List.mem_eraseDups, List.mem_filterMap] at hc
    obtain ⟨it, hm, he⟩ := hc
    cases it <;> simp at he
    subst he
    exact hit _ hm x

end Dali
