import Dali.Index

/-!
# Checking each axiom only where its left side can hold

`Graph.check` evaluates an inclusion at every node. On a large model, such as the canonical model of
an EL knowledge base with one node per name, that is nodes times axioms. But `A ⊓ C` holds only at
nodes labeled `A`, and `∃r.C` only at neighbors of nodes where `C` can hold. `checkLocal` tests each
inclusion on those nodes; `checkLocal_sound` says a true answer is a true answer of `Graph.check`.
-/

namespace Dali
open Concept
namespace Graph

/-- A list containing every node where the concept can hold; `none` stands for all nodes. A nominal
holds only at its own node `nm a` (v0.58), so an assertion {a} ⊑ C is checked at one node -/
def candNodes (named : String → List Nat) (nbr : Nat → List Nat) (nm : String → Nat := fun _ => 0) :
    Concept → Option (List Nat)
  | .bot => some []
  | .atom a => some (named a)
  | .nom a => some [nm a]
  | .and c d => match candNodes named nbr nm c, candNodes named nbr nm d with
    | some x, some y => some (if x.length ≤ y.length then x else y)
    | some x, none => some x
    | none, o => o
  | .ex _ c => (candNodes named nbr nm c).map (·.flatMap nbr)
  | _ => none

theorem mem_candNodes (R : RBox) (g : Graph) (named : String → List Nat)
    (hn : ∀ i < g.n, ∀ a ∈ g.lab i, i ∈ named a) (c : Concept) :
    ∀ i < g.n, holds R g c i = true → ∀ l, candNodes named (nbrIds (adjacency R g)) g.nomOf c = some l → i ∈ l := by
  induction c with
  | bot => intro i _ h; simp [holds] at h
  | atom a =>
    intro i hi h l hl
    simp only [candNodes, Option.some.injEq] at hl
    subst hl
    exact hn i hi a (by simpa [holds] using h)
  | and c d ihc ihd =>
    intro i hi h l hl
    simp only [holds, Bool.and_eq_true] at h
    simp only [candNodes] at hl
    split at hl
    · rename_i x y hx hy
      simp only [Option.some.injEq] at hl
      subst hl
      split
      · exact ihc i hi h.1 x hx
      · exact ihd i hi h.2 y hy
    · rename_i x hx _
      simp only [Option.some.injEq] at hl
      subst hl
      exact ihc i hi h.1 x hx
    · exact ihd i hi h.2 l hl
  | ex r c ih =>
    intro i _ h l hl
    simp only [holds, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
    obtain ⟨j, hj, hr, hc⟩ := h
    simp only [candNodes, Option.map_eq_some_iff] at hl
    obtain ⟨m, hm, rfl⟩ := hl
    refine List.mem_flatMap.2 ⟨j, ih j hj hc m hm, ?_⟩
    have hr' : related (adjacency R g) i r j = true := by rw [adjacency_eq]; exact hr
    exact related_adj_mem R g j i r hr'
  | top => intro i _ _ l hl; simp [candNodes] at hl
  | neg => intro i _ _ l hl; simp [candNodes] at hl
  | or => intro i _ _ l hl; simp [candNodes] at hl
  | all => intro i _ _ l hl; simp [candNodes] at hl
  | atLeast => intro i _ _ l hl; simp [candNodes] at hl
  | atMost => intro i _ _ l hl; simp [candNodes] at hl
  | nom a =>
    intro i _ h l hl
    simp only [candNodes, Option.some.injEq] at hl
    subst hl
    simp [holds, sem, interp] at h
    simp [h]
  | self => intro i _ _ l hl; simp [candNodes] at hl
  | data => intro i _ _ l hl; simp [candNodes] at hl

/-- Each label with each node that has it -/
def labelPairs (g : Graph) : List (String × Nat) :=
  g.nodes.flatMap fun i => (g.lab i).map fun a => (a, i)

def labelIndex (g : Graph) : AxIdx (String × Nat) := AxIdx.build (fun p => some p.1) (labelPairs g)

def namedIn (ix : AxIdx (String × Nat)) (a : String) : List Nat := (ix.keyed.getD a []).map (·.2)

theorem mem_namedIn (g : Graph) (i : Nat) (hi : i < g.n) (a : String) (ha : a ∈ g.lab i) :
    i ∈ namedIn (labelIndex g) a := by
  have hp : (a, i) ∈ labelPairs g :=
    List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨a, ha, rfl⟩⟩
  have h := AxIdx.has_foldl (fun p : String × Nat => some p.1) (labelPairs g).reverse
    { free := [], keyed := {} } (a, i) (Or.inl (List.mem_reverse.2 hp))
  change AxIdx.Has _ (labelIndex g) (a, i) at h
  rcases h with ⟨h1, _⟩ | ⟨b, h1, h2⟩
  · cases h1
  · simp only [Option.some.injEq] at h1
    subst h1
    exact List.mem_map.2 ⟨_, h2, rfl⟩

/-- Existential checks visit only the successors for the requested role. -/
def exIndexed (ix : Table SuccIndex) (n i : Nat) (s : Role) (p : Nat → Bool) : Bool :=
  ((ix.get i).getD s []).any fun j => decide (j < n) && p j

theorem exIndexed_eq (rows : Table Row) (n i : Nat) (s : Role) (p : Nat → Bool) :
    exIndexed (roleRows rows n) n i s p = exRow rows n i s p := by
  rw [exRow_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [exIndexed, List.any_eq_true, mem_roleRows, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  simp only [and_left_comm]

/-- A single target is enough for every positive upper bound, even with
parallel edges. Avoid scanning the whole domain for functional roles. -/
def oneTarget (l : List Nat) : Bool := l.all (· == l.headD 0)

theorem oneTarget_bound (rows : Table Row) (n i : Nat) (r : Role) (p : Fin n → Bool)
    (h : oneTarget (((roleRows rows n).get i).getD r []) = true) :
    ((List.finRange n).filter fun j => related rows i r j.val && p j).length ≤ 1 := by
  have eq (j : Fin n) (hj : j ∈ (List.finRange n).filter fun k => related rows i r k.val && p k) :
      j.val = (((roleRows rows n).get i).getD r []).headD 0 := by
    have hr := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hj).2
    exact beq_iff_eq.mp (List.all_eq_true.mp h _ ((mem_roleRows rows n i j.val r).mpr hr.1))
  generalize hl : (List.finRange n).filter (fun j => related rows i r j.val && p j) = l at *
  have hn : l.Nodup := hl ▸ (List.nodup_finRange n).sublist List.filter_sublist
  cases l with
  | nil => simp
  | cons a l =>
    apply List.Nodup.length_le_of_subset (l₂ := [a]) hn
    intro b hb
    exact List.mem_singleton.mpr (Fin.ext ((eq b hb).trans (eq a (by simp)).symm))

/-- `holdsRow` through `exIndexed` and label sets shared across all inclusions -/
def holdsRowB (g : Graph) (values : Table (Option Value)) (sets : Table (Std.HashSet String)) (rows : Table Row) (roles : Table SuccIndex) : Concept → Nat → Bool
  | .top, _ => true
  | .bot, _ => false
  | .atom a, i => (sets.get i).contains a
  | .neg c, i => !holdsRowB g values sets rows roles c i
  | .and c d, i => holdsRowB g values sets rows roles c i && holdsRowB g values sets rows roles d i
  | .or c d, i => holdsRowB g values sets rows roles c i || holdsRowB g values sets rows roles d i
  | .ex r c, i => exIndexed roles g.n i r fun j => holdsRowB g values sets rows roles c j
  | .all r c, i => allRow rows g.n i r fun j => holdsRowB g values sets rows roles c j
  | .atLeast n r c, i =>
    n ≤ ((List.finRange g.n).filter fun j => related rows i r j.val && holdsRowB g values sets rows roles c j.val).length
  | .atMost n r c, i =>
    (decide (0 < n) && oneTarget ((roles.get i).getD r [])) ||
      decide (((List.finRange g.n).filter fun j => related rows i r j.val && holdsRowB g values sets rows roles c j.val).length ≤ n)
  | .nom a, i => i == g.nomOf a
  | .self r, i => related rows i r i
  | .data a, i => atValue values a i

theorem holdsRowB_eq (g : Graph) (rows : Table Row) (c : Concept) :
    ∀ i, holdsRowB g (valTable g) (labSets g) rows (roleRows rows g.n) c i = holdsRow g rows c i := by
  induction c with
  | data a => intro i; exact congrFun (atValue_eq g a) i
  | atom a => intro i; exact labSets_mem g i a
  | ex r c ih => intro i; simp only [holdsRowB, holdsRow, ih]; exact exIndexed_eq rows g.n i r _
  | neg c ih => intro i; simp only [holdsRowB, holdsRow, ih]
  | and c d ihc ihd => intro i; simp only [holdsRowB, holdsRow, ihc, ihd]
  | or c d ihc ihd => intro i; simp only [holdsRowB, holdsRow, ihc, ihd]
  | all r c ih => intro i; simp only [holdsRowB, holdsRow, ih]
  | atLeast n r c ih => intro i; simp only [holdsRowB, holdsRow, ih]
  | atMost n r c ih =>
    intro i
    simp only [holdsRowB, holdsRow, ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => h.elim (fun h => Nat.le_trans (oneTarget_bound rows g.n i r _ h.2) h.1) id, Or.inr⟩
  | _ => intro i; rfl

/-- `c ⊑ d` at the nodes where `c` can hold -/
def inclLocal (g : Graph) (sets : Table (Std.HashSet String)) (rows : Table Row) (roles : Table SuccIndex) (named : String → List Nat)
    (c d : Concept) (values : Table (Option Value) := valTable g) : Bool :=
  let at_ := fun i => !holdsRowB g values sets rows roles c i || holdsRowB g values sets rows roles d i
  match candNodes named (nbrIds rows) g.nomOf c with
  | some l => l.all at_
  | none => g.nodes.all at_

theorem inclLocal_sound (R : RBox) (g : Graph) (c d : Concept)
    (h : inclLocal g (labSets g) (adjacency R g) (roleRows (adjacency R g) g.n) (namedIn (labelIndex g)) c d = true) :
    ∀ i < g.n, holds R g c i = true → holds R g d i = true := by
  intro i hi hc
  have at_ : (!holdsRowB g (valTable g) (labSets g) (adjacency R g) (roleRows (adjacency R g) g.n) c i ||
      holdsRowB g (valTable g) (labSets g) (adjacency R g) (roleRows (adjacency R g) g.n) d i) = true := by
    unfold inclLocal at h
    split at h
    · rename_i l hl
      exact List.all_eq_true.1 h i
        (mem_candNodes R g _ (fun j hj a ha => mem_namedIn g j hj a ha) c i hi hc l hl)
    · exact List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [holdsRowB_eq g _ c, holdsRowB_eq g _ d] at at_
  simpa [holdsRow_eq, hc] using at_

/-- `check` with every axiom tested only where it can fail -/
def checkLocal (K : KB) (g : Graph) : Bool :=
  let rows := adjacency K.rbox g
  let sets := labSets g
  let ix := labelIndex g
  let named := namedIn ix
  let roles := roleRows rows g.n
  let values := valTable g
  (K.defs.all fun p => inclLocal g sets rows roles named (.atom p.1) p.2 values && inclLocal g sets rows roles named p.2 (.atom p.1) values) &&
  -- Assertions {a} ⊑ C through `assertsRef`, which looks nominals up in a hash map (v0.58.1)
  assertsRef K.rbox g (K.gcis.filter isNomGCI) &&
  ((K.gcis.filter (!isNomGCI ·)).all fun p => inclLocal g sets rows roles named p.1 p.2 values) &&
  checkOn { K with gcis := [], defs := [] } g

theorem checkLocal_sound (K : KB) (g : Graph) (h : checkLocal K g = true) : check K g = true := by
  simp only [checkLocal, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hd, ha⟩, hg⟩, hr⟩ := h
  rw [assertsRef_eq] at ha
  simp only [checkGCIs, nodes, List.all_eq_true, List.mem_range] at ha
  rw [checkOn_eq] at hr
  rw [check_eq]
  simp only [referenceCheck, Bool.and_eq_true] at hr ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hr
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  · simp only [checkDefs, nodes, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro i hi p hp
    apply Bool.eq_iff_iff.mpr
    exact ⟨inclLocal_sound _ g _ _ (hd p hp).1 i hi, inclLocal_sound _ g _ _ (hd p hp).2 i hi⟩
  · simp only [checkGCIs, nodes, List.all_eq_true, List.mem_range]
    intro i hi p hp
    cases hc : holds K.rbox g p.1 i
    · rfl
    · by_cases hn : isNomGCI p = true
      · simpa [hc] using ha i hi p (List.mem_filter.2 ⟨hp, hn⟩)
      · simpa using inclLocal_sound _ g _ _ (hg p (List.mem_filter.2 ⟨hp, by simpa using hn⟩)) i hi hc

end Graph
end Dali
