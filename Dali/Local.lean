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

/-- Adds a role unless it is there -/
def addNew (l : List Role) (s : Role) : List Role := if l.contains s then l else s :: l

theorem mem_foldl_addNew (x : Role) : ∀ (l acc : List Role), (x ∈ acc ∨ x ∈ l) → x ∈ l.foldl addNew acc
  | [], acc, h => by simpa using h
  | s :: l, acc, h => by
    apply mem_foldl_addNew x l
    simp only [List.mem_cons] at h
    rcases h with h | h | h
    · left; unfold addNew; split <;> simp [h]
    · left; subst h; unfold addNew; split
      · rename_i hc; simpa using hc
      · simp
    · right; exact h

/-- The roles on the backward edges of each node, each once (v0.58.1). A node that many nodes point
to has a long backward list; `exRowB` skips it when the role is not among these -/
def bwdRoles (rows : Table Row) (n : Nat) : Array (List Role) :=
  Array.ofFn fun i : Fin n => ((rows.get i.val).backward.flatMap (·.2)).foldl addNew []

theorem bwdRoles_mem (rows : Table Row) (n i : Nat) (l : List Role) (h : (bwdRoles rows n)[i]? = some l)
    (e : Nat × List Role) (he : e ∈ (rows.get i).backward) (s : Role) (hs : s ∈ e.2) : s ∈ l := by
  unfold bwdRoles at h
  rw [Array.getElem?_ofFn] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact mem_foldl_addNew s _ [] (Or.inr (List.mem_flatMap.2 ⟨e, he, hs⟩))
  · simp at h

/-- `exRow`, with the backward list read only when the role occurs on it -/
def exRowB (rows : Table Row) (bt : Array (List Role)) (n i : Nat) (s : Role) (p : Nat → Bool) : Bool :=
  let row := rows.get i
  row.forward.any (fun e => decide (e.1 < n) && e.2.contains s && p e.1) ||
    ((bt[i]?.map (·.contains s)).getD true &&
      row.backward.any (fun e => decide (e.1 < n) && e.2.contains s && p e.1))

theorem exRowB_eq (rows : Table Row) (bt : Array (List Role)) (n i : Nat) (s : Role) (p : Nat → Bool)
    (hb : ∀ l, bt[i]? = some l → ∀ e ∈ (rows.get i).backward, ∀ s ∈ e.2, s ∈ l) :
    exRowB rows bt n i s p = exRow rows n i s p := by
  simp only [exRowB, exRow]
  cases ho : bt[i]? with
  | none => simp
  | some l =>
    by_cases hs : s ∈ l
    · simp [hs]
    · have hn : ((rows.get i).backward.any fun e => decide (e.1 < n) && e.2.contains s && p e.1) = false := by
        rw [List.any_eq_false]
        intro e he h
        simp only [Bool.and_eq_true, List.contains_iff_mem] at h
        exact hs (hb l ho e he s h.1.2)
      have hc : ((some l).map (·.contains s)).getD true = false := by simp [hs]
      rw [hc, Bool.false_and, hn]

/-- `holdsRow` through `exRowB` -/
def holdsRowB (g : Graph) (rows : Table Row) (bt : Array (List Role)) : Concept → Nat → Bool
  | .top, _ => true
  | .bot, _ => false
  | .atom a, i => (g.lab i).contains a
  | .neg c, i => !holdsRowB g rows bt c i
  | .and c d, i => holdsRowB g rows bt c i && holdsRowB g rows bt d i
  | .or c d, i => holdsRowB g rows bt c i || holdsRowB g rows bt d i
  | .ex r c, i => exRowB rows bt g.n i r fun j => holdsRowB g rows bt c j
  | .all r c, i => allRow rows g.n i r fun j => holdsRowB g rows bt c j
  | .atLeast n r c, i =>
    n ≤ ((List.finRange g.n).filter fun j => related rows i r j.val && holdsRowB g rows bt c j.val).length
  | .atMost n r c, i =>
    ((List.finRange g.n).filter fun j => related rows i r j.val && holdsRowB g rows bt c j.val).length ≤ n
  | .nom a, i => i == g.nomOf a
  | .self r, i => related rows i r i
  | .data a, i => g.inRange a i

theorem holdsRowB_eq (g : Graph) (rows : Table Row) (bt : Array (List Role))
    (hb : ∀ i l, bt[i]? = some l → ∀ e ∈ (rows.get i).backward, ∀ s ∈ e.2, s ∈ l) (c : Concept) :
    ∀ i, holdsRowB g rows bt c i = holdsRow g rows c i := by
  induction c with
  | ex r c ih => intro i; simp only [holdsRowB, holdsRow, ih]; exact exRowB_eq rows bt g.n i r _ (hb i)
  | neg c ih => intro i; simp only [holdsRowB, holdsRow, ih]
  | and c d ihc ihd => intro i; simp only [holdsRowB, holdsRow, ihc, ihd]
  | or c d ihc ihd => intro i; simp only [holdsRowB, holdsRow, ihc, ihd]
  | all r c ih => intro i; simp only [holdsRowB, holdsRow, ih]
  | atLeast n r c ih => intro i; simp only [holdsRowB, holdsRow, ih]
  | atMost n r c ih => intro i; simp only [holdsRowB, holdsRow, ih]
  | _ => intro i; rfl

/-- `c ⊑ d` at the nodes where `c` can hold -/
def inclLocal (g : Graph) (rows : Table Row) (bt : Array (List Role)) (named : String → List Nat)
    (c d : Concept) : Bool :=
  let at_ := fun i => !holdsRowB g rows bt c i || holdsRowB g rows bt d i
  match candNodes named (nbrIds rows) g.nomOf c with
  | some l => l.all at_
  | none => g.nodes.all at_

theorem inclLocal_sound (R : RBox) (g : Graph) (c d : Concept)
    (h : inclLocal g (adjacency R g) (bwdRoles (adjacency R g) g.n) (namedIn (labelIndex g)) c d = true) :
    ∀ i < g.n, holds R g c i = true → holds R g d i = true := by
  intro i hi hc
  have hb := fun i l h => bwdRoles_mem (adjacency R g) g.n i l h
  have at_ : (!holdsRowB g (adjacency R g) (bwdRoles (adjacency R g) g.n) c i ||
      holdsRowB g (adjacency R g) (bwdRoles (adjacency R g) g.n) d i) = true := by
    unfold inclLocal at h
    split at h
    · rename_i l hl
      exact List.all_eq_true.1 h i
        (mem_candNodes R g _ (fun j hj a ha => mem_namedIn g j hj a ha) c i hi hc l hl)
    · exact List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [holdsRowB_eq g _ _ hb c, holdsRowB_eq g _ _ hb d] at at_
  simpa [holdsRow_eq, hc] using at_

/-- `check` with every axiom tested only where it can fail -/
def checkLocal (K : KB) (g : Graph) : Bool :=
  let rows := adjacency K.rbox g
  let ix := labelIndex g
  let named := namedIn ix
  let bt := bwdRoles rows g.n
  (K.defs.all fun p => inclLocal g rows bt named (.atom p.1) p.2 && inclLocal g rows bt named p.2 (.atom p.1)) &&
  -- Assertions {a} ⊑ C through `assertsRef`, which looks nominals up in a hash map (v0.58.1)
  assertsRef K.rbox g (K.gcis.filter isNomGCI) &&
  ((K.gcis.filter (!isNomGCI ·)).all fun p => inclLocal g rows bt named p.1 p.2) &&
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
