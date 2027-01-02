import Dali.KB
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# Finite graph models and certificate checking (v0.2)

With general TBoxes, models are in general no longer finite trees: "Person ⊑ ∃hasParent.Person"
has only infinite tree models, and blocking is needed to fold such a tree into a finite graph with
cycles. `Graph` is such a finite graph: nodes 0…n-1, each node labeled with atomic concepts and
each edge with a role name.

`Graph.interp R g` is the interpretation it induces, with domain `Fin n`. Role s connects i and j
iff there is an edge from i to j whose role r satisfies r ⊑* s, so the role hierarchy holds
automatically.

`holds` evaluates concepts on the graph, and `holds_iff` proves that this agrees with Tarskian
semantics. `check` evaluates every axiom of the KB at every node, and `check_sound` proves that if
the check passes, the graph is a model of the KB. This is how counter-models produced by the
reasoner are verified. The model-building part of the reasoner need not be proved correct: if it
builds a wrong model, the check fails and the reasoner honestly answers "unknown".
-/

namespace Dali
open Concept

structure Graph where
  labels : Array (List String)
  edges : List (Nat × Role × Nat)
  /-- The node denoted by nominal a (v0.5); nominals not listed denote node 0 -/
  noms : List (String × Nat) := []
  /-- The nodes that stand for data values (v0.15) -/
  vals : List (Nat × Value) := []
  deriving Repr, Inhabited

namespace Graph

abbrev n (g : Graph) : Nat := g.labels.size

/-- The atomic concepts at node i -/
def lab (g : Graph) (i : Nat) : List String := g.labels.getD i []

/-- The node denoted by nominal a -/
def nomOf (g : Graph) (a : String) : Nat := (g.noms.lookup a).getD 0

/-- The data value of node i -/
def valOf (g : Graph) (i : Nat) : Option Value := g.vals.lookup i

def inRange (g : Graph) (a : DAtom) (i : Nat) : Bool := match g.valOf i with
  | some v => a.mem v
  | none => false

/-- Nodes i and j are related by s: there is an edge i —r→ j with r(x, y) implying s(x, y),
or an edge j —r→ i with r(x, y) implying s(y, x) (inverse roles, v0.3) -/
def roleB (R : RBox) (g : Graph) (s : Role) (i j : Nat) : Bool :=
  g.edges.any (fun e => e.1 == i && e.2.2 == j && (upF R e.2.1).contains s) ||
  g.edges.any (fun e => e.1 == j && e.2.2 == i && (upB R e.2.1).contains s)

def interp (R : RBox) (g : Graph) : Interp where
  Δ := Fin g.n
  conc a i := a ∈ g.lab i.val
  role s i j := g.roleB R s i.val j.val = true
  nm a i := i.val = g.nomOf a
  val i := g.valOf i.val

/-- Evaluate the truth value of a concept at node i of the graph -/
def holds (R : RBox) (g : Graph) : Concept → Nat → Bool
  | .top, _ => true
  | .bot, _ => false
  | .atom a, i => (g.lab i).contains a
  | .neg c, i => !holds R g c i
  | .and c d, i => holds R g c i && holds R g d i
  | .or c d, i => holds R g c i || holds R g d i
  | .ex r c, i => (List.range g.n).any fun j => g.roleB R r i j && holds R g c j
  | .all r c, i => (List.range g.n).all fun j => !g.roleB R r i j || holds R g c j
  | .atLeast n r c, i => n ≤ ((List.finRange g.n).filter fun j => g.roleB R r i j.val && holds R g c j.val).length
  | .atMost n r c, i => ((List.finRange g.n).filter fun j => g.roleB R r i j.val && holds R g c j.val).length ≤ n
  | .nom a, i => i == g.nomOf a
  | .self r, i => g.roleB R r i i
  | .data a, i => g.inRange a i

/-- Model checking is correct: the computed truth value is the truth value under Tarskian semantics -/
theorem holds_iff (R : RBox) (g : Graph) (c : Concept) :
    ∀ i : Fin g.n, holds R g c i.val = true ↔ c.sem (interp R g) i := by
  induction c with
  | top => intro i; simp [holds, sem]
  | bot => intro i; simp [holds, sem]
  | atom a => intro i; simp [holds, sem, interp]
  | neg c ih => intro i; simp [holds, sem, ← ih]
  | and c d ihc ihd => intro i; simp [holds, sem, ihc, ihd]
  | or c d ihc ihd => intro i; simp [holds, sem, ihc, ihd]
  | ex r c ih =>
    intro i
    simp only [holds, sem, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro ⟨j, hj, hr, hc⟩
      exact ⟨⟨j, hj⟩, hr, (ih ⟨j, hj⟩).1 hc⟩
    · rintro ⟨j, hr, hc⟩
      exact ⟨j.val, j.isLt, hr, (ih j).2 hc⟩
  | all r c ih =>
    intro i
    simp only [holds, sem, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro h j hr
      rcases h j.val j.isLt with h | h
      · exact absurd hr (by simp [interp, h])
      · exact (ih j).1 h
    · intro h j hj
      by_cases hr : g.roleB R r i.val j = true
      · exact .inr ((ih ⟨j, hj⟩).2 (h ⟨j, hj⟩ hr))
      · exact .inl (by simpa using hr)
  | nom a => intro i; simp [holds, sem, interp]
  | self r => intro i; simp [holds, sem, interp]
  | data a =>
    intro i
    simp only [holds, sem, interp, inRange]
    cases g.valOf i.val <;> simp
  | atLeast n r c ih =>
    intro i
    simp only [holds, sem, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨_, (List.nodup_finRange _).sublist List.filter_sublist, h, fun y hy => ?_⟩
      have hy' := Bool.and_eq_true_iff.1 (List.mem_filter.1 hy).2
      exact ⟨hy'.1, (ih y).1 hy'.2⟩
    · rintro ⟨l, hn, hl, hs⟩
      refine Nat.le_trans hl (List.Nodup.length_le_of_subset hn fun y hy => ?_)
      exact List.mem_filter.2 ⟨List.mem_finRange y, Bool.and_eq_true_iff.2 ⟨(hs y hy).1, (ih y).2 (hs y hy).2⟩⟩
  | atMost n r c ih =>
    intro i
    simp only [holds, sem, decide_eq_true_eq]
    constructor
    · intro h l hn hs
      refine Nat.le_trans (List.Nodup.length_le_of_subset hn fun y hy => ?_) h
      exact List.mem_filter.2 ⟨List.mem_finRange y, Bool.and_eq_true_iff.2 ⟨(hs y hy).1, (ih y).2 (hs y hy).2⟩⟩
    · intro h
      refine h _ ((List.nodup_finRange _).sublist List.filter_sublist) fun y hy => ?_
      have hy' := Bool.and_eq_true_iff.1 (List.mem_filter.1 hy).2
      exact ⟨hy'.1, (ih y).1 hy'.2⟩

/-! ## Checking whether a graph is a model of a KB -/

def nodes (g : Graph) : List Nat := List.range g.n

def checkDefs (R : RBox) (g : Graph) (defs : List (String × Concept)) : Bool :=
  g.nodes.all fun i => defs.all fun p => holds R g (.atom p.1) i == holds R g p.2 i

def checkGCIs (R : RBox) (g : Graph) (gcis : List (Concept × Concept)) : Bool :=
  g.nodes.all fun i => gcis.all fun p => !holds R g p.1 i || holds R g p.2 i

def checkIncl (R : RBox) (g : Graph) : Bool :=
  R.incl.all fun p => g.nodes.all fun i => g.nodes.all fun j =>
    !g.roleB R p.1 i j || g.roleB R p.2 i j

def checkTrans (R : RBox) (g : Graph) : Bool :=
  R.trans.all fun t => g.nodes.all fun i => g.nodes.all fun j =>
    !g.roleB R t i j || g.nodes.all fun k => !g.roleB R t j k || g.roleB R t i k

def checkInv (R : RBox) (g : Graph) : Bool :=
  R.inv.all fun p => g.nodes.all fun i => g.nodes.all fun j =>
    g.roleB R p.1 i j == g.roleB R p.2 j i

/-- Every rs-path that starts at i ends at a node related to x by t. `rel` is the edge relation. -/
def chainFrom (g : Graph) (rel : Nat → Role → Nat → Bool) (x : Nat) (t : Role) :
    List Role → Nat → Bool
  | [], i => rel x t i
  | r :: rs, i => g.nodes.all fun k => !rel i r k || chainFrom g rel x t rs k

def checkChains (R : RBox) (g : Graph) (rel : Nat → Role → Nat → Bool) : Bool :=
  R.chains.all fun p => g.nodes.all fun i => chainFrom g rel i p.2 p.1 i

def checkDisj (R : RBox) (g : Graph) (rel : Nat → Role → Nat → Bool) : Bool :=
  R.disj.all fun p => g.nodes.all fun i => g.nodes.all fun j => !(rel i p.1 j && rel i p.2 j)

theorem chainFrom_sound (R : RBox) (g : Graph) (x : Fin g.n) (t : Role) : ∀ rs (i : Fin g.n),
    chainFrom g (fun i s j => g.roleB R s i j) x.val t rs i.val = true →
    ∀ y, KB.Path (interp R g).role rs i y → (interp R g).role t x y := by
  intro rs
  induction rs with
  | nil => intro i h y hy; cases hy; exact h
  | cons r rs ih =>
    rintro i h y ⟨z, hz, hy⟩
    simp only [chainFrom, nodes, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true'] at h
    rcases h z.val z.isLt with h | h
    · exact absurd hz (by simp [interp, h])
    · exact ih z h y hy

/-- The node denoted by every nominal lies in the graph -/
def checkNoms (g : Graph) : Bool := 0 < g.n && g.noms.all (·.2 < g.n)

/-- Different nodes stand for different data values -/
def checkVals (g : Graph) : Bool := decide (g.vals.map (·.2)).Nodup

local instance : Hashable Value := ⟨fun v => hash (DAtom.value v).toStr⟩

private def freshValues (seen : Std.HashSet Value) : List Value → Bool
  | [] => true
  | v :: vs => !seen.contains v && freshValues (seen.insert v) vs

private theorem freshValues_iff (seen : Std.HashSet Value) (vs : List Value) :
    freshValues seen vs = true ↔ vs.Nodup ∧ ∀ v ∈ vs, v ∉ seen := by
  induction vs generalizing seen with
  | nil => simp [freshValues]
  | cons v vs ih =>
    simp [freshValues, ih, List.nodup_cons, Std.HashSet.mem_insert]
    grind

def checkValsFast (g : Graph) : Bool := freshValues {} (g.vals.map Prod.snd)

@[csimp] theorem checkVals_fast : @checkVals = @checkValsFast := by
  funext g
  exact Bool.eq_iff_iff.mpr (by simp [checkVals, checkValsFast, freshValues_iff])

theorem checkVals_sound {g : Graph} (h : checkVals g = true) {i j : Nat} {v : Value}
    (hi : g.valOf i = some v) (hj : g.valOf j = some v) : i = j := by
  have mem : ∀ {k}, g.valOf k = some v → (k, v) ∈ g.vals := by
    intro k hk
    obtain ⟨l₁, l₂, he, _⟩ := List.lookup_eq_some_iff.1 hk
    rw [he]; simp
  have go : ∀ l : List (Nat × Value), (l.map (·.2)).Nodup → (i, v) ∈ l → (j, v) ∈ l → i = j := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons p l ih =>
      intro hn h1 h2
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 h1 with e1 | h1 <;> rcases List.mem_cons.1 h2 with e2 | h2
      · exact (Prod.mk.inj (e1.trans e2.symm)).1
      · exact absurd (List.mem_map.2 ⟨_, h2, by rw [← e1]⟩) hn.1
      · exact absurd (List.mem_map.2 ⟨_, h1, by rw [← e2]⟩) hn.1
      · exact ih hn.2 h1 h2
  exact go _ (of_decide_eq_true h) (mem hi) (mem hj)

/-- Graph g is a model of KB K -/
def referenceCheck (K : KB) (g : Graph) : Bool :=
  checkDefs K.rbox g K.defs && checkGCIs K.rbox g K.gcis &&
  checkIncl K.rbox g && checkTrans K.rbox g && checkInv K.rbox g &&
  checkChains K.rbox g (fun i s j => g.roleB K.rbox s i j) &&
  checkDisj K.rbox g (fun i s j => g.roleB K.rbox s i j) && checkNoms g && checkVals g

/-! ### Indexed checking

Cache rows only for the finite domain. Falling back on other indices makes the
equations extensional, including for malformed graphs. -/
-- An explicit array matters here. A function returning a function can be
-- eta-expanded by the compiler, rebuilding the table at each lookup.
structure Table (α : Type) where
  rows : Array α
  fallback : Nat → α

def Table.get (t : Table α) (i : Nat) : α :=
  if h : i < t.rows.size then t.rows[i] else t.fallback i

private def table (n : Nat) (f : Nat → α) : Table α :=
  ⟨Array.ofFn (fun i : Fin n => f i.val), f⟩

private theorem table_eq (n : Nat) (f : Nat → α) : (table n f).get = f := by
  funext i
  unfold table Table.get
  split
  · rw [Array.getElem_ofFn]
  · rfl

/-- For each source, index forward and inverse edges with their superroles. -/
structure Row where
  forward : List (Nat × List Role)
  backward : List (Nat × List Role)

def adjacency (R : RBox) (g : Graph) : Table Row :=
  table g.n fun i =>
    let forward := (g.edges.filter fun e => e.1 == i).map fun e => (e.2.2, upF R e.2.1)
    let backward := (g.edges.filter fun e => e.2.2 == i).map fun e => (e.1, upB R e.2.1)
    ⟨forward, backward⟩

/-- The role closures of the roles on edges, each computed once (v0.45) -/
def upMemo (R : RBox) (g : Graph) : Std.HashMap Role (List Role × List Role) :=
  g.edges.foldl (fun m e => if m.contains e.2.1 then m else m.insert e.2.1 (roleUp R e.2.1)) {}

theorem upMemo_get (R : RBox) (g : Graph) (r : Role) :
    ((upMemo R g)[r]?).getD (roleUp R r) = roleUp R r := by
  have key : ∀ (l : List (Nat × Role × Nat)) (m : Std.HashMap Role (List Role × List Role)),
      (∀ k v, m[k]? = some v → v = roleUp R k) →
      ∀ k v, (l.foldl (fun m e => if m.contains e.2.1 then m else m.insert e.2.1 (roleUp R e.2.1)) m)[k]? = some v →
        v = roleUp R k := by
    intro l
    induction l with
    | nil => intro m hm; exact hm
    | cons e l ih =>
      intro m hm
      apply ih
      intro k v h
      simp only at h
      split at h
      · exact hm k v h
      · rw [Std.HashMap.getElem?_insert] at h
        split at h
        · rename_i hk
          simp only [beq_iff_eq] at hk
          subst hk
          simp only [Option.some.injEq] at h
          exact h.symm
        · exact hm k v h
  cases h : (upMemo R g)[r]? with
  | none => rfl
  | some v => exact key g.edges {} (by intro k v h; simp at h) r v h

/-- The items of `l` distributed over `n` buckets in one pass, each bucket in the order of `l` -/
def buckets {α β : Type} (n : Nat) (key : α → Nat) (val : α → β) (l : List α) : Array (List β) :=
  l.foldr (fun x a => a.modify (key x) (val x :: ·)) (Array.replicate n [])

theorem buckets_size {α β : Type} (n : Nat) (key : α → Nat) (val : α → β) (l : List α) :
    (buckets n key val l).size = n := by
  induction l with
  | nil => simp [buckets]
  | cons x l ih => simp only [buckets, List.foldr_cons, Array.size_modify]; exact ih

theorem buckets_get {α β : Type} (n : Nat) (key : α → Nat) (val : α → β) (l : List α) (i : Nat)
    (hi : i < n) : (buckets n key val l).getD i [] = (l.filter fun x => key x == i).map val := by
  induction l with
  | nil => simp [buckets, Array.getD_eq_getD_getElem?, hi]
  | cons x l ih =>
    have hs : i < (buckets n key val l).size := by rw [buckets_size]; exact hi
    have e : buckets n key val (x :: l) = (buckets n key val l).modify (key x) (val x :: ·) := rfl
    rw [e, Array.getD_eq_getD_getElem?, Array.getElem?_modify, List.filter_cons]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs, Option.getD_some] at ih
    by_cases h : key x = i
    · simp [h, Array.getElem?_eq_getElem hs, ih]
    · simp [h, Array.getElem?_eq_getElem hs, ih]

/-- `adjacency` with the closures from `upMemo`, and the edges of all nodes collected in one pass
instead of a pass per node -/
def adjacencyFast (R : RBox) (g : Graph) : Table Row :=
  let m := upMemo R g
  let fwd := fun (e : Nat × Role × Nat) => (e.2.2, (m[e.2.1]?.getD (roleUp R e.2.1)).1)
  let bwd := fun (e : Nat × Role × Nat) => (e.1, (m[e.2.1]?.getD (roleUp R e.2.1)).2)
  let fs := buckets g.n (·.1) fwd g.edges
  let bs := buckets g.n (·.2.2) bwd g.edges
  ⟨Array.ofFn fun i : Fin g.n => ⟨fs.getD i.val [], bs.getD i.val []⟩,
   fun i => ⟨(g.edges.filter fun e => e.1 == i).map fwd, (g.edges.filter fun e => e.2.2 == i).map bwd⟩⟩

@[csimp] theorem adjacency_eq_fast : @adjacency = @adjacencyFast := by
  funext R g
  simp only [adjacency, adjacencyFast, table, upMemo_get, upF, upB, Table.mk.injEq, and_true]
  congr 1
  funext i
  rw [buckets_get _ _ _ _ _ i.isLt, buckets_get _ _ _ _ _ i.isLt]

def related (rows : Table Row) (i : Nat) (s : Role) (j : Nat) : Bool :=
  let row := rows.get i
  row.forward.any (fun e => e.1 == j && e.2.contains s) ||
    row.backward.any (fun e => e.1 == j && e.2.contains s)

theorem adjacency_eq (R : RBox) (g : Graph) :
    related (adjacency R g) = fun i s j => g.roleB R s i j := by
  funext i s j
  simp only [related, adjacency, table_eq, List.any_map, Function.comp_def, List.any_filter, roleB]
  congr 1
  · apply List.any_congr rfl
    intro a
    simp [Bool.and_assoc]
  · apply List.any_congr rfl
    intro a
    simp [Bool.and_assoc, Bool.and_left_comm]

/-- Some node reached from i by role s in the adjacency row, within the domain, satisfies p.
Each entry of the row is visited once. -/
def exRow (rows : Table Row) (n : Nat) (i : Nat) (s : Role) (p : Nat → Bool) : Bool :=
  let row := rows.get i
  row.forward.any (fun e => decide (e.1 < n) && e.2.contains s && p e.1) ||
    row.backward.any (fun e => decide (e.1 < n) && e.2.contains s && p e.1)

/-- Every node reached from i by role s in the adjacency row, within the domain, satisfies p -/
def allRow (rows : Table Row) (n : Nat) (i : Nat) (s : Role) (p : Nat → Bool) : Bool :=
  let row := rows.get i
  row.forward.all (fun e => !(decide (e.1 < n) && e.2.contains s) || p e.1) &&
    row.backward.all (fun e => !(decide (e.1 < n) && e.2.contains s) || p e.1)

theorem exRow_eq (rows : Table Row) (n i : Nat) (s : Role) (p : Nat → Bool) :
    exRow rows n i s p = (List.range n).any fun j => related rows i s j && p j := by
  apply Bool.eq_iff_iff.mpr
  simp only [exRow, related, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem]
  constructor
  · rintro (⟨e, he, ⟨hlt, hc⟩, hp⟩ | ⟨e, he, ⟨hlt, hc⟩, hp⟩)
    · exact ⟨e.1, hlt, .inl ⟨e, he, rfl, hc⟩, hp⟩
    · exact ⟨e.1, hlt, .inr ⟨e, he, rfl, hc⟩, hp⟩
  · rintro ⟨j, hlt, ⟨e, he, rfl, hc⟩ | ⟨e, he, rfl, hc⟩, hp⟩
    · exact .inl ⟨e, he, ⟨hlt, hc⟩, hp⟩
    · exact .inr ⟨e, he, ⟨hlt, hc⟩, hp⟩

theorem all_not_any (l : List α) (f p : α → Bool) :
    (l.all fun e => !f e || p e) = !(l.any fun e => f e && !p e) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons, List.any_cons, ih]; cases f a <;> cases p a <;> simp

theorem allRow_eq (rows : Table Row) (n i : Nat) (s : Role) (p : Nat → Bool) :
    allRow rows n i s p = (List.range n).all fun j => !related rows i s j || p j := by
  have h : allRow rows n i s p = !exRow rows n i s (fun j => !p j) := by
    simp only [allRow, exRow, all_not_any, Bool.not_or]
  rw [h, exRow_eq, all_not_any]

/-- The data value of each node -/
def valTable (g : Graph) : Table (Option Value) := table g.n g.valOf

/-- `valTable` from a hash map of the values, for the compiled code (v0.45) -/
def valTableFast (g : Graph) : Table (Option Value) :=
  let m : Std.HashMap Nat Value := g.vals.foldr (fun p m => m.insert p.1 p.2) {}
  table g.n fun i => m[i]?

theorem vals_foldr_get (l : List (Nat × Value)) (i : Nat) :
    (l.foldr (fun p m => m.insert p.1 p.2) ({} : Std.HashMap Nat Value))[i]? = l.lookup i := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert, ih]
    by_cases h : k = i
    · subst h; simp [List.lookup]
    · have h' : (i == k) = false := by simp [Ne.symm h]
      simp [List.lookup, h, h']

@[csimp] theorem valTable_eq_fast : @valTable = @valTableFast := by
  funext g
  simp only [valTable, valTableFast, vals_foldr_get]
  rfl

/-- Compute the extension of each subconcept once for a whole graph. The labels of node i are
`sets.get i`, read through `mem`: lists in the kernel, hash sets in compiled code (v0.42). -/
def extensionW {σ : Type} (sets : Table σ) (mem : σ → String → Bool) (g : Graph) (rows : Table Row) :
    Concept → Table Bool
  | .top => table g.n fun _ => true
  | .bot => table g.n fun _ => false
  | .atom a => table g.n fun i => mem (sets.get i) a
  | .nom a => let k := g.nomOf a; table g.n fun i => i == k  -- the lookup once, not once per node
  | .self r => table g.n fun i => related rows i r i
  | .data a =>
    let vt := valTable g
    table g.n fun i => match vt.get i with | some v => a.mem v | none => false
  | .neg c =>
    let v := extensionW sets mem g rows c
    table g.n fun i => !v.get i
  | .and c d =>
    let v := extensionW sets mem g rows c
    let w := extensionW sets mem g rows d
    table g.n fun i => v.get i && w.get i
  | .or c d =>
    let v := extensionW sets mem g rows c
    let w := extensionW sets mem g rows d
    table g.n fun i => v.get i || w.get i
  | .ex r c =>
    let v := extensionW sets mem g rows c
    table g.n fun i => exRow rows g.n i r v.get
  | .all r c =>
    let v := extensionW sets mem g rows c
    table g.n fun i => allRow rows g.n i r v.get
  | .atLeast n r c =>
    let v := extensionW sets mem g rows c
    table g.n fun i => n ≤ ((List.finRange g.n).filter fun j => related rows i r j.val && v.get j.val).length
  | .atMost n r c =>
    let v := extensionW sets mem g rows c
    table g.n fun i => ((List.finRange g.n).filter fun j => related rows i r j.val && v.get j.val).length ≤ n

/-- The labels of each node, as lists -/
def labLists (g : Graph) : Table (List String) := table g.n g.lab

def extensionB (g : Graph) (rows : Table Row) : Concept → Table Bool :=
  extensionW (labLists g) (fun l a => l.contains a) g rows

theorem extensionW_eq (R : RBox) (g : Graph) {σ : Type} (sets : Table σ) (mem : σ → String → Bool)
    (hm : ∀ i a, mem (sets.get i) a = (g.lab i).contains a) (c : Concept) :
    (extensionW sets mem g (adjacency R g) c).get = g.holds R c := by
  induction c with
  | ex r c ih =>
    funext i
    simp only [extensionW, table_eq, holds, ih]
    rw [exRow_eq, adjacency_eq]
  | all r c ih =>
    funext i
    simp only [extensionW, table_eq, holds, ih]
    rw [allRow_eq, adjacency_eq]
  | _ =>
    funext i
    simp_all only [extensionW, table_eq, holds, valTable, inRange]
    all_goals simp [adjacency_eq]

theorem labLists_mem (g : Graph) : ∀ i a, (fun l a => List.contains l a) ((labLists g).get i) a = (g.lab i).contains a := by
  intro i a; simp [labLists, table_eq]

theorem extensionB_eq (R : RBox) (g : Graph) (c : Concept) :
    (extensionB g (adjacency R g) c).get = g.holds R c :=
  extensionW_eq R g _ _ (labLists_mem g) c

/-- The nodes that appear in the row of i. A node related to i by any role is among them. -/
def nbrIds (rows : Table Row) (i : Nat) : List Nat :=
  (rows.get i).forward.map (·.1) ++ (rows.get i).backward.map (·.1)

theorem related_mem (rows : Table Row) (i : Nat) (s : Role) (j : Nat)
    (h : related rows i s j = true) : j ∈ nbrIds rows i := by
  simp only [related, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  simp only [nbrIds, List.mem_append, List.mem_map]
  rcases h with ⟨e, he, hj, _⟩ | ⟨e, he, hj, _⟩
  · exact Or.inl ⟨e, he, hj⟩
  · exact Or.inr ⟨e, he, hj⟩

/-- A test that can fail only at nodes related to i needs to look only at the row of i. -/
theorem all_range_nbrs (rows : Table Row) (n i : Nat) (s : Role) (f : Nat → Bool)
    (hf : ∀ j, f j = false → related rows i s j = true) :
    (List.range n).all f = (nbrIds rows i).all fun j => decide (n ≤ j) || f j := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h j _
    by_cases hj : n ≤ j
    · exact Or.inl hj
    · exact Or.inr (h j (by omega))
  · intro h j hj
    cases hfj : f j
    · exact absurd (h j (related_mem rows i s j (hf j hfj))) (by simp [hfj]; omega)
    · rfl

/-- Test f at the nodes below n: through the row of i when it is shorter than n, else at every node.
Both give the same answer when f can fail only at nodes related to i. -/
def allNear (rows : Table Row) (n i : Nat) (f : Nat → Bool) : Bool :=
  if (rows.get i).forward.length + (rows.get i).backward.length < n then
    (nbrIds rows i).all fun j => decide (n ≤ j) || f j
  else (List.range n).all f

theorem allNear_eq (rows : Table Row) (n i : Nat) (s : Role) (f : Nat → Bool)
    (hf : ∀ j, f j = false → related rows i s j = true) :
    allNear rows n i f = (List.range n).all f := by
  unfold allNear
  split
  · exact (all_range_nbrs rows n i s f hf).symm
  · rfl

/-- `allNear` when f can fail only at the nodes of the row of i (v0.45) -/
theorem allNear_eq_mem (rows : Table Row) (n i : Nat) (f : Nat → Bool)
    (hf : ∀ j, f j = false → j ∈ nbrIds rows i) :
    allNear rows n i f = (List.range n).all f := by
  unfold allNear
  split
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h j hj
      cases hfj : f j
      · exact absurd (h j (hf j hfj)) (by simp [hfj]; omega)
      · rfl
    · intro h j _
      by_cases hj : n ≤ j
      · exact Or.inl hj
      · exact Or.inr (h j (by omega))
  · rfl

/-- An edge between i and j puts j in the row of i, whichever way it points -/
theorem related_adj_mem (R : RBox) (g : Graph) (i j : Nat) (s : Role)
    (h : related (adjacency R g) j s i = true) : j ∈ nbrIds (adjacency R g) i := by
  simp only [related, adjacency, table_eq, Bool.or_eq_true, List.any_eq_true, List.mem_map,
    List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
  simp only [nbrIds, adjacency, table_eq, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
  rcases h with ⟨_, ⟨e, ⟨he, h1⟩, rfl⟩, h2, _⟩ | ⟨_, ⟨e, ⟨he, h1⟩, rfl⟩, h2, _⟩
  · exact Or.inr ⟨_, ⟨e, ⟨he, h2⟩, rfl⟩, h1⟩
  · exact Or.inl ⟨_, ⟨e, ⟨he, h2⟩, rfl⟩, h1⟩

/-- The roles from node i to each of its neighbors, by neighbor -/
def rowMap (l : List (Nat × List Role)) : Std.HashMap Nat (List Role) :=
  l.foldl (fun m e => m.insert e.1 (m.getD e.1 [] ++ e.2)) {}

theorem rowMap_contains (l : List (Nat × List Role)) (j : Nat) (s : Role) :
    ((rowMap l).getD j []).contains s = l.any (fun e => e.1 == j && e.2.contains s) := by
  have key : ∀ (l : List (Nat × List Role)) (m : Std.HashMap Nat (List Role)),
      ((l.foldl (fun m e => m.insert e.1 (m.getD e.1 [] ++ e.2)) m).getD j []).contains s =
        ((m.getD j []).contains s || l.any (fun e => e.1 == j && e.2.contains s)) := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons e l ih =>
      intro m
      rw [List.foldl_cons, ih, List.any_cons, Std.HashMap.getD_insert]
      by_cases h : e.1 = j
      · simp [h, Bool.or_assoc]
      · have he : (e.1 == j) = false := by simpa using h
        simp [h, he]
  rw [rowMap, key]
  simp

/-- Hash maps of the neighbors for the nodes with many of them: the transitivity check asks about
every pair of neighbors, and a hub of a transitive role has thousands -/
def hubMaps (n : Nat) (rows : Table Row) : Table (Option (Std.HashMap Nat (List Role))) :=
  table n fun i =>
    let row := rows.get i
    if row.forward.length + row.backward.length ≤ 32 then none
    else some (rowMap (row.forward ++ row.backward))

/-- `related` through `maps` where there is one. `maps` is an argument, so that it is built once -/
def relatedIn (rows : Table Row) (maps : Table (Option (Std.HashMap Nat (List Role))))
    (i : Nat) (s : Role) (j : Nat) : Bool :=
  match maps.get i with
  | none => related rows i s j
  | some m => (m.getD j []).contains s

theorem relatedIn_hubMaps (n : Nat) (rows : Table Row) : relatedIn rows (hubMaps n rows) = related rows := by
  funext i s j
  simp only [relatedIn, hubMaps, table_eq]
  split
  · rfl
  · rename_i m h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h
      subst h
      rw [rowMap_contains, List.any_append]
      rfl

theorem relatedIn_none (rows : Table Row) : relatedIn rows ⟨#[], fun _ => none⟩ = related rows := by
  funext i s j
  simp [relatedIn, Table.get]

/-- Successors by role, shared by all chains. The union includes backward
edges because an inverse role may contribute a successor. -/
abbrev SuccIndex := Std.HashMap Role (List Nat)

def indexRoles (row : Row) : SuccIndex :=
  let pairs := (row.forward ++ row.backward).flatMap fun e => e.2.map (fun r => (r, e.1))
  pairs.foldl (fun m e => m.insert e.1 (e.2 :: m.getD e.1 [])) {}

theorem mem_indexRoles (rows : Table Row) (i k : Nat) (r : Role) :
    k ∈ (indexRoles (rows.get i)).getD r [] ↔ related rows i r k = true := by
  have key (l : List (Role × Nat)) (m : SuccIndex) :
      k ∈ (l.foldl (fun m e => m.insert e.1 (e.2 :: m.getD e.1 [])) m).getD r [] ↔
      (r, k) ∈ l ∨ k ∈ m.getD r [] := by
    induction l generalizing m with
    | nil => simp
    | cons e l ih =>
      rcases e with ⟨s, j⟩
      rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
      by_cases h : s = r
      · simp [h, or_left_comm, or_assoc]
      · have he : (s == r) = false := by simpa using h
        simp [he, Ne.symm h]
  rw [indexRoles, key]
  have pair (a : Nat) (b : List Role) : (∃ t ∈ b, t = r ∧ a = k) ↔ a = k ∧ r ∈ b := by
    constructor
    · rintro ⟨_, ht, rfl, ha⟩; exact ⟨ha, ht⟩
    · rintro ⟨ha, hr⟩; exact ⟨r, hr, rfl, ha⟩
  simp [List.mem_flatMap, related, List.any_eq_true, pair]

def roleRows (rows : Table Row) (n : Nat) : Table SuccIndex :=
  table n fun i => indexRoles (rows.get i)

theorem mem_roleRows (rows : Table Row) (n i k : Nat) (r : Role) :
    k ∈ ((roleRows rows n).get i).getD r [] ↔ related rows i r k = true := by
  simp only [roleRows, table_eq, mem_indexRoles]

/-- `chainFrom` over the successor tables of the roles of the chain: only the paths there are -/
def chainSucc (ix : Table SuccIndex) (adj : Nat → Role → Nat → Bool) (n x : Nat) (t : Role) : List Role → Nat → Bool
  | [], i => adj x t i
  | s :: ss, i => ((ix.get i).getD s []).all fun k => decide (n ≤ k) || chainSucc ix adj n x t ss k

theorem chainSucc_eq (g : Graph) (rows : Table Row) (x : Nat) (t : Role) : ∀ (rs : List Role) (i : Nat),
    chainSucc (roleRows rows g.n) (related rows) g.n x t rs i =
      chainFrom g (related rows) x t rs i := by
  intro rs
  induction rs with
  | nil => intro i; rfl
  | cons r rs ih =>
    intro i
    simp only [chainSucc, chainFrom, nodes, ih]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, mem_roleRows, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true']
    constructor
    · intro h k hk
      cases hr : related rows i r k
      · exact Or.inl rfl
      · rcases h k hr with h | h
        · omega
        · exact Or.inr h
    · intro h k hr
      by_cases hk : g.n ≤ k
      · exact Or.inl hk
      · rcases h k (by omega) with h | h
        · rw [hr] at h; cases h
        · exact Or.inr h

/-- Every path through the roles `rs` ends at a node related to its start by `t` -/
def chainOK (g : Graph) (ix : Table SuccIndex) (adj : Nat → Role → Nat → Bool) (rs : List Role) (t : Role) : Bool :=
  g.nodes.all fun i => chainSucc ix adj g.n i t rs i

theorem chainOK_eq (g : Graph) (rows : Table Row) (rs : List Role) (t : Role) :
    chainOK g (roleRows rows g.n) (related rows) rs t = g.nodes.all fun i => chainFrom g (related rows) i t rs i := by
  simp only [chainOK, chainSucc_eq]

/-- A sufficient test for all role inclusions. Each edge contributes two lists to
    the relation. If both respect the inclusions, so does their union over edges. -/
def closedRoles (R : RBox) (g : Graph) : Bool :=
  R.incl.isEmpty || (Std.HashSet.ofList (g.edges.map (·.2.1))).toList.all fun r =>
    let u := roleUp R r
    R.incl.all fun p =>
      (!u.1.contains p.1 || u.1.contains p.2) && (!u.2.contains p.1 || u.2.contains p.2)

theorem closedRoles_ok (R : RBox) (g : Graph) :
    (closedRoles R g || checkIncl R g) = checkIncl R g := by
  cases h : closedRoles R g with
  | false => simp
  | true =>
    simp only [Bool.true_or, eq_comm (a := true), checkIncl, List.all_eq_true]
    intro p hp i _ j _
    simp only [closedRoles, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at h
    rcases h with h | h
    · simp [h] at hp
    have step (e : Nat × Role × Nat) (he : e ∈ g.edges) :=
      h e.2.1 (by
        simp only [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]
        exact List.mem_map.2 ⟨e, he, rfl⟩) p hp
    simp only [Bool.or_eq_true, Bool.not_eq_true', roleB, List.any_eq_true, Bool.and_eq_true, upF, upB]
    by_cases h₁ : g.roleB R p.1 i j = false
    · left
      simpa only [roleB, upF, upB] using h₁
    right
    simp only [Bool.not_eq_false, roleB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h₁
    rcases h₁ with ⟨e, he, hij, hs⟩ | ⟨e, he, hij, hs⟩
    · left
      refine ⟨e, he, hij, ?_⟩
      have ht := (Bool.and_eq_true _ _).mp (step e he) |>.1
      unfold upF at hs
      simpa only [hs, Bool.not_true, Bool.false_or] using ht
    · right
      refine ⟨e, he, hij, ?_⟩
      have ht := (Bool.and_eq_true _ _).mp (step e he) |>.2
      unfold upB at hs
      simpa only [hs, Bool.not_true, Bool.false_or] using ht

def indexedCheckW {σ : Type} (sets : Table σ) (mem : σ → String → Bool) (K : KB) (g : Graph)
    (hubs : Table Row → Table (Option (Std.HashMap Nat (List Role))) := fun _ => ⟨#[], fun _ => none⟩) :
    Bool :=
  let rows := adjacency K.rbox g
  let maps := hubs rows
  let adj := relatedIn rows maps
  let ix := roleRows rows g.n
  let ext := extensionW sets mem g rows
  (K.defs.all fun p =>
    let v := ext (.atom p.1)
    let w := ext p.2
    g.nodes.all fun i => v.get i == w.get i) &&
  (K.gcis.all fun p =>
    let v := ext p.1
    let w := ext p.2
    g.nodes.all fun i => !v.get i || w.get i) &&
  (closedRoles K.rbox g || K.rbox.incl.all fun p => g.nodes.all fun i => allNear rows g.n i fun j =>
    !adj i p.1 j || adj i p.2 j) &&
  (K.rbox.trans.all fun t => chainOK g ix adj [t, t] t) &&
  (K.rbox.inv.all fun p => g.nodes.all fun i => allNear rows g.n i fun j =>
    adj i p.1 j == adj j p.2 i) && (K.rbox.chains.all fun p => chainOK g ix adj p.1 p.2) &&
  (K.rbox.disj.all fun p => g.nodes.all fun i => allNear rows g.n i fun j => !(adj i p.1 j && adj i p.2 j)) &&
  checkNoms g && checkVals g

theorem swapAll (l : List α) (r : List β) (f : α → β → Bool) :
    (l.all fun x => r.all (f x)) = (r.all fun y => l.all fun x => f x y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h y hy x hx => h x hx y hy, fun h x hx y hy => h y hy x hx⟩

def indexedCheck (K : KB) (g : Graph) : Bool := indexedCheckW (labLists g) (fun l a => l.contains a) K g

/-- The labels of each node, as hash sets -/
def labSets (g : Graph) : Table (Std.HashSet String) := table g.n fun i => Std.HashSet.ofList (g.lab i)

theorem labSets_mem (g : Graph) (i : Nat) (a : String) :
    ((labSets g).get i).contains a = (g.lab i).contains a := by
  simp [labSets, table_eq, Std.HashSet.contains_ofList]

/-- `indexedCheck` with the labels of each node in a hash set, built once per check (v0.42) -/
def indexedCheckFast (K : KB) (g : Graph) : Bool :=
  indexedCheckW (labSets g) (fun s a => s.contains a) K g (hubMaps g.n)

theorem indexedCheckW_eq {σ : Type} (sets : Table σ) (mem : σ → String → Bool) (K : KB) (g : Graph)
    (hm : ∀ i a, mem (sets.get i) a = (g.lab i).contains a) :
    indexedCheckW sets mem K g = referenceCheck K g := by
  have hincl : (K.rbox.incl.all fun p => g.nodes.all fun i => allNear (adjacency K.rbox g) g.n i fun j =>
      !related (adjacency K.rbox g) i p.1 j || related (adjacency K.rbox g) i p.2 j) =
      (K.rbox.incl.all fun p => g.nodes.all fun i => g.nodes.all fun j =>
        !related (adjacency K.rbox g) i p.1 j || related (adjacency K.rbox g) i p.2 j) := by
    apply List.all_congr rfl
    intro p
    apply List.all_congr rfl
    intro i
    exact allNear_eq _ g.n i p.1 _ (by intro j h; simp at h; exact h.1)
  have htrans : (K.rbox.trans.all fun t =>
      chainOK g (roleRows (adjacency K.rbox g) g.n) (related (adjacency K.rbox g)) [t, t] t) =
      (K.rbox.trans.all fun t => g.nodes.all fun i => g.nodes.all fun j =>
        !related (adjacency K.rbox g) i t j || g.nodes.all fun k =>
          !related (adjacency K.rbox g) j t k || related (adjacency K.rbox g) i t k) := by
    simp only [chainOK_eq, chainFrom]
  have hinv : (K.rbox.inv.all fun p => g.nodes.all fun i => allNear (adjacency K.rbox g) g.n i fun j =>
      related (adjacency K.rbox g) i p.1 j == related (adjacency K.rbox g) j p.2 i) =
      (K.rbox.inv.all fun p => g.nodes.all fun i => g.nodes.all fun j =>
        related (adjacency K.rbox g) i p.1 j == related (adjacency K.rbox g) j p.2 i) := by
    apply List.all_congr rfl
    intro p
    apply List.all_congr rfl
    intro i
    apply allNear_eq_mem
    intro j h
    cases h1 : related (adjacency K.rbox g) i p.1 j
    · rw [h1] at h
      exact related_adj_mem K.rbox g i j p.2 (by simpa using h)
    · exact related_mem _ i p.1 j h1
  have hchains : (K.rbox.chains.all fun p =>
      chainOK g (roleRows (adjacency K.rbox g) g.n) (related (adjacency K.rbox g)) p.1 p.2) =
      checkChains K.rbox g (related (adjacency K.rbox g)) := by
    simp only [chainOK_eq, checkChains]
  have hdisj : (K.rbox.disj.all fun p => g.nodes.all fun i => allNear (adjacency K.rbox g) g.n i fun j =>
      !(related (adjacency K.rbox g) i p.1 j && related (adjacency K.rbox g) i p.2 j)) =
      checkDisj K.rbox g (related (adjacency K.rbox g)) := by
    unfold checkDisj
    apply List.all_congr rfl
    intro p
    apply List.all_congr rfl
    intro i
    exact allNear_eq _ g.n i p.1 _ (by intro j h; simp at h; exact h.1)
  simp only [indexedCheckW, relatedIn_none]
  rw [hincl, htrans, hinv, hchains, hdisj]
  simp only [referenceCheck, checkDefs, checkGCIs, checkIncl, checkTrans, checkInv, extensionW_eq K.rbox g sets mem hm]
  rw [swapAll K.defs g.nodes, swapAll K.gcis g.nodes, adjacency_eq]
  have hc := closedRoles_ok K.rbox g
  unfold checkIncl at hc
  rw [hc]

theorem indexedCheck_eq (K : KB) (g : Graph) : indexedCheck K g = referenceCheck K g :=
  indexedCheckW_eq _ _ K g (labLists_mem g)

@[csimp] theorem indexedCheck_eq_fast : @indexedCheck = @indexedCheckFast := by
  funext K g
  have h : indexedCheckFast K g = indexedCheckW (labSets g) (fun s a => s.contains a) K g := by
    unfold indexedCheckFast indexedCheckW
    simp only [relatedIn_hubMaps, relatedIn_none]
  rw [indexedCheck_eq, h, indexedCheckW_eq]
  exact labSets_mem g

/-- false only if c holds at no node: a name that no node has, and what needs one (v0.29) -/
def mayHold (g : Graph) : Concept → Bool
  | .bot => false
  | .atom a => g.labels.toList.any (·.contains a)
  | .and c d => mayHold g c && mayHold g d
  | .or c d => mayHold g c || mayHold g d
  | .ex _ c => mayHold g c
  | _ => true

theorem holds_of_mayHold (R : RBox) (g : Graph) :
    ∀ (c : Concept) (i : Nat), mayHold g c = false → holds R g c i = false
  | .bot, _, _ => rfl
  | .atom a, i, h => by
    simp only [mayHold, List.any_eq_false] at h
    simp only [holds, lab, Array.getD_eq_getD_getElem?]
    cases hi : g.labels[i]? with
    | none => rfl
    | some l =>
      obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.1 hi
      simpa using h _ (Array.getElem_mem_toList hlt)
  | .and c d, i, h => by
    simp only [mayHold, Bool.and_eq_false_iff] at h
    simp only [holds, Bool.and_eq_false_iff]
    exact h.imp (holds_of_mayHold R g c i) (holds_of_mayHold R g d i)
  | .or c d, i, h => by
    simp only [mayHold, Bool.or_eq_false_iff] at h
    simp [holds, holds_of_mayHold R g c i h.1, holds_of_mayHold R g d i h.2]
  | .ex r c, i, h => by
    simp only [mayHold] at h
    simp [holds, holds_of_mayHold R g c _ h]
  | .top, _, h => by simp [mayHold] at h
  | .neg _, _, h => by simp [mayHold] at h
  | .all .., _, h => by simp [mayHold] at h
  | .atLeast .., _, h => by simp [mayHold] at h
  | .atMost .., _, h => by simp [mayHold] at h
  | .nom _, _, h => by simp [mayHold] at h
  | .self _, _, h => by simp [mayHold] at h
  | .data _, _, h => by simp [mayHold] at h

/-- The atoms that label some node, as a hash set -/
def labelSet (g : Graph) : Std.HashSet String := Std.HashSet.ofList g.labels.toList.flatten

/-- `mayHold` with the labels of the graph collected once: for many concepts on one graph -/
def mayHoldS (S : Std.HashSet String) : Concept → Bool
  | .bot => false
  | .atom a => S.contains a
  | .and c d => mayHoldS S c && mayHoldS S d
  | .or c d => mayHoldS S c || mayHoldS S d
  | .ex _ c => mayHoldS S c
  | _ => true

theorem mayHoldS_eq (g : Graph) : ∀ c, mayHoldS (labelSet g) c = mayHold g c
  | .bot => rfl
  | .atom a => by
    simp only [mayHoldS, mayHold, labelSet, Std.HashSet.contains_ofList]
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.any_eq_true, List.mem_flatten]
  | .and c d => by simp only [mayHoldS, mayHold, mayHoldS_eq g c, mayHoldS_eq g d]
  | .or c d => by simp only [mayHoldS, mayHold, mayHoldS_eq g c, mayHoldS_eq g d]
  | .ex _ c => by simp only [mayHoldS, mayHold, mayHoldS_eq g c]
  | .top | .neg _ | .all .. | .atLeast .. | .atMost .. | .nom _ | .self _ | .data _ => rfl

/-- The inclusions whose left side may hold somewhere, and the definitions whose sides may; the
others hold trivially -/
def relevantRef (K : KB) (g : Graph) : KB :=
  { K with gcis := K.gcis.filter fun p => mayHold g p.1,
           defs := K.defs.filter fun p => mayHold g (.atom p.1) || mayHold g p.2 }

/-- `relevantRef` with the labels of the graph collected once in a hash set, not scanned for every axiom -/
def relevantSet (K : KB) (g : Graph) : KB :=
  let S := labelSet g
  { K with gcis := K.gcis.filter fun p => mayHoldS S p.1,
           defs := K.defs.filter fun p => mayHoldS S (.atom p.1) || mayHoldS S p.2 }

theorem relevantSet_eq (K : KB) (g : Graph) : relevantSet K g = relevantRef K g := by
  simp only [relevantSet, relevantRef, mayHoldS_eq]

/-- The compiler uses the hash set version. The kernel keeps `relevantRef`, which it can evaluate in
`decide` proofs (it cannot reduce hash sets); `relevantSet_eq` is the proof that they agree. -/
@[csimp] theorem relevantRef_eq_relevantSet : @relevantRef = @relevantSet := by
  funext K g; exact (relevantSet_eq K g).symm

def relevant (K : KB) (g : Graph) : KB := relevantRef K g

theorem relevant_eq (K : KB) (g : Graph) : relevant K g = relevantRef K g := rfl

theorem referenceCheck_relevant (K : KB) (g : Graph) :
    referenceCheck (relevant K g) g = referenceCheck K g := by
  rw [relevant_eq]
  have : checkGCIs K.rbox g (K.gcis.filter fun p => mayHold g p.1) = checkGCIs K.rbox g K.gcis := by
    unfold checkGCIs
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_filter]
    constructor
    · intro h i hi p hp
      cases hm : mayHold g p.1
      · simp [holds_of_mayHold K.rbox g p.1 i hm]
      · exact h i hi p ⟨hp, hm⟩
    · intro h i hi p hp
      exact h i hi p hp.1
  have hd : checkDefs K.rbox g (K.defs.filter fun p => mayHold g (.atom p.1) || mayHold g p.2) =
      checkDefs K.rbox g K.defs := by
    unfold checkDefs
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_filter]
    constructor
    · intro h i hi p hp
      cases hm : (mayHold g (.atom p.1) || mayHold g p.2)
      · simp only [Bool.or_eq_false_iff] at hm
        simp [holds_of_mayHold K.rbox g _ i hm.1, holds_of_mayHold K.rbox g _ i hm.2]
      · exact h i hi p ⟨hp, hm⟩
    · intro h i hi p hp
      exact h i hi p hp.1
  simp only [referenceCheck, relevantRef, this, hd]

/-- An inclusion {a} ⊑ C holds when C holds at the node of a, the only node where {a} holds (v0.38).
An ABox with n individuals has up to n² assertions {a} ⊑ ¬{b}; each is one evaluation, not one table. -/
def isNomGCI (p : Concept × Concept) : Bool := match p.1 with | .nom _ => true | _ => false

/-- `holds` at one node, where `look` finds the node of a nominal: ∃r.{b} is one edge test, the edge to
the node of b, and ¬{b} and {b} one comparison -/
def holdsAtL (look : String → Nat) (R : RBox) (g : Graph) : Concept → Nat → Bool
  | .ex r (.nom b), i => decide (look b < g.n) && g.roleB R r i (look b)
  | .neg (.nom b), i => !(i == look b)
  | .nom b, i => i == look b
  | c, i => holds R g c i

theorem holdsAtL_eq {look : String → Nat} (R : RBox) (g : Graph) (hl : ∀ a, look a = g.nomOf a)
    (c : Concept) (i : Nat) : holdsAtL look R g c i = holds R g c i := by
  unfold holdsAtL
  split
  · rename_i r b
    rw [hl]
    apply Bool.eq_iff_iff.mpr
    simp only [holds, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
      beq_iff_eq]
    constructor
    · intro ⟨hl, h⟩; exact ⟨_, hl, h, rfl⟩
    · rintro ⟨j, hj, h, rfl⟩; exact ⟨hj, h⟩
  · rename_i b
    rw [hl]; rfl
  · rename_i b
    rw [hl]; rfl
  · rfl

def gciAtL (look : String → Nat) (R : RBox) (g : Graph) (p : Concept × Concept) : Bool := match p.1 with
  | .nom a => !decide (look a < g.n) || holdsAtL look R g p.2 (look a)
  | _ => g.nodes.all fun i => !holds R g p.1 i || holds R g p.2 i

theorem gciAtL_eq {look : String → Nat} (R : RBox) (g : Graph) (hl : ∀ a, look a = g.nomOf a)
    (p : Concept × Concept) :
    gciAtL look R g p = g.nodes.all fun i => !holds R g p.1 i || holds R g p.2 i := by
  unfold gciAtL
  split
  · rename_i a h
    rw [h, holdsAtL_eq R g hl, hl]
    apply Bool.eq_iff_iff.mpr
    simp only [holds, nodes, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true, List.mem_range, beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h i hi
      by_cases he : i = g.nomOf a
      · subst he
        rcases h with h | h
        · exact absurd hi h
        · exact Or.inr h
      · exact Or.inl he
    · intro h
      by_cases hl : g.nomOf a < g.n
      · rcases h _ hl with h | h
        · exact absurd rfl h
        · exact Or.inr h
      · exact Or.inl hl
  · rfl

/-- The inclusions {a} ⊑ C of l, each tested at the node of a -/
def assertsRef (R : RBox) (g : Graph) (l : List (Concept × Concept)) : Bool := l.all (gciAtL g.nomOf R g)

/-- The nodes of the nominals in a hash map, for the compiled code -/
def nomTable (g : Graph) : Std.HashMap String Nat := g.noms.foldr (fun p m => m.insert p.1 p.2) {}

theorem nomTable_get (l : List (String × Nat)) (a : String) :
    (l.foldr (fun p m => m.insert p.1 p.2) ({} : Std.HashMap String Nat))[a]? = l.lookup a := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert, ih]
    by_cases h : k = a
    · subst h; simp [List.lookup]
    · have h' : (a == k) = false := by simp [Ne.symm h]
      simp [List.lookup, h, h']

/-- `holds` at one node through the adjacency rows (v0.44): ∃, ∀ and self visit the row of the node
only, not every edge for every node -/
def holdsRow (g : Graph) (rows : Table Row) : Concept → Nat → Bool
  | .top, _ => true
  | .bot, _ => false
  | .atom a, i => (g.lab i).contains a
  | .neg c, i => !holdsRow g rows c i
  | .and c d, i => holdsRow g rows c i && holdsRow g rows d i
  | .or c d, i => holdsRow g rows c i || holdsRow g rows d i
  | .ex r c, i => exRow rows g.n i r fun j => holdsRow g rows c j
  | .all r c, i => allRow rows g.n i r fun j => holdsRow g rows c j
  | .atLeast n r c, i =>
    n ≤ ((List.finRange g.n).filter fun j => related rows i r j.val && holdsRow g rows c j.val).length
  | .atMost n r c, i =>
    ((List.finRange g.n).filter fun j => related rows i r j.val && holdsRow g rows c j.val).length ≤ n
  | .nom a, i => i == g.nomOf a
  | .self r, i => related rows i r i
  | .data a, i => g.inRange a i

theorem holdsRow_eq (R : RBox) (g : Graph) (c : Concept) :
    holdsRow g (adjacency R g) c = holds R g c := by
  induction c with
  | ex r c ih =>
    funext i
    simp only [holdsRow, holds, ih]
    rw [exRow_eq, adjacency_eq]
  | all r c ih =>
    funext i
    simp only [holdsRow, holds, ih]
    rw [allRow_eq, adjacency_eq]
  | _ =>
    funext i
    simp_all only [holdsRow, holds]
    all_goals simp [adjacency_eq]

theorem valTable_get (g : Graph) : (valTable g).get = g.valOf := table_eq _ _

def atValue (values : Table (Option Value)) (a : DAtom) (i : Nat) : Bool :=
  match values.get i with | some v => a.mem v | none => false

theorem atValue_eq (g : Graph) (a : DAtom) : atValue (valTable g) a = g.inRange a := by
  funext i
  simp only [atValue, valTable_get, inRange]

private def assertionRow (g : Graph) (rows : Table Row) (values : Table (Option Value))
    (c : Concept) (i : Nat) : Bool :=
  match c with
  | .ex r (.data a) => exRow rows g.n i r (atValue values a)
  | .neg (.data a) => !atValue values a i
  | _ => holdsRow g rows c i

private theorem assertionRow_eq (g : Graph) (rows : Table Row) (c : Concept) (i : Nat) :
    assertionRow g rows (valTable g) c i = holdsRow g rows c i := by
  unfold assertionRow
  split <;> simp [holdsRow, atValue_eq]

/-- `gciAtL` with the node of a nominal looked up in `look` and the rest evaluated by `holdsRow` -/
def gciAtRow (R : RBox) (look : String → Nat) (g : Graph) (rows : Table Row) (values : Table (Option Value)) (p : Concept × Concept) : Bool :=
  match p.1 with
  | .nom a => !decide (look a < g.n) || match p.2 with
    | .ex r (.nom b) => decide (look b < g.n) && related rows (look a) r (look b)
    | .neg (.nom b) => !(look a == look b)
    -- {a} ⊑ {b} (same individuals): `holdsRow` would find b in the list of nominals (v0.60)
    | .nom b => look a == look b
    | c => assertionRow g rows values c (look a)
  | _ => g.nodes.all fun i => !holds R g p.1 i || holds R g p.2 i

def assertsFast (R : RBox) (g : Graph) (l : List (Concept × Concept)) : Bool :=
  let m := nomTable g
  let rows := adjacency R g
  l.all (gciAtRow R (fun a => m[a]?.getD 0) g rows (valTable g))

@[csimp] theorem assertsRef_eq_assertsFast : @assertsRef = @assertsFast := by
  funext R g l
  simp only [assertsRef, assertsFast, nomTable, nomTable_get]
  have hl : (fun a => (g.noms.lookup a).getD 0) = g.nomOf := rfl
  rw [hl]
  apply List.all_congr rfl
  intro p
  obtain ⟨c, d⟩ := p
  cases c <;> try rfl
  simp only [gciAtL, gciAtRow, holdsAtL]
  split <;> simp [assertionRow_eq, adjacency_eq, holdsRow_eq]

theorem assertsRef_eq (R : RBox) (g : Graph) (l : List (Concept × Concept)) :
    assertsRef R g l = checkGCIs R g l := by
  unfold assertsRef checkGCIs
  rw [swapAll]
  exact List.all_congr rfl fun p => gciAtL_eq R g (fun _ => rfl) p

theorem checkGCIs_split (R : RBox) (g : Graph) (l : List (Concept × Concept)) (P : Concept × Concept → Bool) :
    checkGCIs R g l = (checkGCIs R g (l.filter fun p => !P p) && assertsRef R g (l.filter P)) := by
  rw [assertsRef_eq]
  unfold checkGCIs
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter]
  constructor
  · intro h; exact ⟨fun i hi p hp => h i hi p hp.1, fun i hi p hp => h i hi p hp.1⟩
  · intro ⟨h1, h2⟩ i hi p hp
    cases hP : P p
    · exact h1 i hi p ⟨hp, by simp [hP]⟩
    · exact h2 i hi p ⟨hp, hP⟩

/-- Direct evaluation avoids materializing tables for small certificates. Inclusions whose left
side holds nowhere are skipped (v0.29): in a small model of a large ontology, most of them -/
def check (K : KB) (g : Graph) : Bool :=
  let K' := relevant K g
  if g.n < 8 then referenceCheck K' g else
  indexedCheck { K' with gcis := K'.gcis.filter fun p => !isNomGCI p } g &&
    assertsRef K'.rbox g (K'.gcis.filter isNomGCI)

theorem check_eq (K : KB) (g : Graph) : check K g = referenceCheck K g := by
  rw [← referenceCheck_relevant K g]
  simp only [check]
  split
  · rfl
  · rw [indexedCheck_eq]
    simp only [referenceCheck]
    rw [checkGCIs_split _ g (relevant K g).gcis isNomGCI]
    simp only [Bool.and_comm, Bool.and_left_comm]

theorem nomOf_lt {g : Graph} (h : checkNoms g = true) (a : String) : g.nomOf a < g.n := by
  simp only [checkNoms, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  unfold nomOf
  cases hl : g.noms.lookup a with
  | none => simpa using h.1
  | some v =>
    simp only [Option.getD_some]
    have hm : (a, v) ∈ g.noms := by
      obtain ⟨l₁, l₂, he, _⟩ := List.lookup_eq_some_iff.1 hl
      rw [he]; simp
    exact h.2 _ hm

theorem check_sound (K : KB) (g : Graph) (h : check K g = true) : K.Models (interp K.rbox g) := by
  simp only [check_eq, referenceCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, hg⟩, hi⟩, ht⟩, hv⟩, hc⟩, hx⟩, hn⟩, hw⟩ := h
  simp only [checkDefs, checkGCIs, checkIncl, checkTrans, checkInv, nodes, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hd hg hi ht hv
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp x
    have := hd x.val x.isLt p hp
    have h1 := holds_iff K.rbox g (.atom p.1) x
    have h2 := holds_iff K.rbox g p.2 x
    rw [this] at h1
    exact h1.symm.trans h2
  · intro p hp x hx
    rcases hg x.val x.isLt p hp with h | h
    · exact absurd ((holds_iff _ _ _ x).2 hx) (by simp [h])
    · exact (holds_iff _ _ _ x).1 h
  · intro p hp x y hxy
    rcases hi p hp x.val x.isLt y.val y.isLt with h | h
    · exact absurd hxy (by simp [interp, h])
    · exact h
  · intro t ht' x y z hxy hyz
    rcases ht t ht' x.val x.isLt y.val y.isLt with h | h
    · exact absurd hxy (by simp [interp, h])
    · rcases h z.val z.isLt with h | h
      · exact absurd hyz (by simp [interp, h])
      · exact h
  · intro p hp x y
    have := hv p hp x.val x.isLt y.val y.isLt
    simp only [interp]
    rw [this]
  · intro p hp x
    simp only [checkChains, nodes, List.all_eq_true, List.mem_range] at hc
    exact chainFrom_sound K.rbox g x p.2 p.1 x (hc p hp x.val x.isLt)
  · intro p hp x y h1 h2
    simp only [checkDisj, nodes, List.all_eq_true, List.mem_range] at hx
    have := hx p hp x.val x.isLt y.val y.isLt
    simp only [interp] at h1 h2
    simp [h1, h2] at this
  · intro a
    refine ⟨⟨g.nomOf a, nomOf_lt hn a⟩, rfl, fun y hy => Fin.ext hy⟩
  · intro x y v hx hy
    exact Fin.ext (checkVals_sound hw hx hy)

end Graph

end Dali

namespace Dali.Graph

/-- Pretty-printing: one node per line, showing the atomic concepts it belongs to and the nodes it links to -/
def render (g : Graph) (indent : String := "    ") : List String :=
  (List.range g.n).map fun i =>
    let ls := g.lab i
    let ns := (g.noms.filter (·.2 == i)).map fun p => "{" ++ p.1 ++ "}"
    let ls := ns ++ (match g.valOf i with | some v => ["[" ++ (DAtom.value v).toStr ++ "]"] | none => []) ++ ls
    let atoms := if ls.isEmpty then "(nothing)" else ", ".intercalate ls
    let out := (g.edges.filter (·.1 == i)).reverse.map fun (_, r, j) => s!"—{r}→ x{j}"
    indent ++ s!"x{i} : {atoms}" ++ (if out.isEmpty then "" else "    " ++ "  ".intercalate out)

end Dali.Graph
