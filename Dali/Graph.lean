import Dali.KB
import Std.Data.HashSet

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

/-- Compute the extension of each subconcept once for a whole graph. -/
def extensionB (g : Graph) (adj : Nat → Role → Nat → Bool) (nb : Nat → List Nat) : Concept → Table Bool
  | .top => table g.n fun _ => true
  | .bot => table g.n fun _ => false
  | .atom a => table g.n fun i => (g.lab i).contains a
  | .nom a => let k := g.nomOf a; table g.n fun i => i == k  -- the lookup once, not once per node
  | .self r => table g.n fun i => adj i r i
  | .data a => table g.n fun i => g.inRange a i
  | .neg c =>
    let v := extensionB g adj nb c
    table g.n fun i => !v.get i
  | .and c d =>
    let v := extensionB g adj nb c
    let w := extensionB g adj nb d
    table g.n fun i => v.get i && w.get i
  | .or c d =>
    let v := extensionB g adj nb c
    let w := extensionB g adj nb d
    table g.n fun i => v.get i || w.get i
  | .ex r c =>
    let v := extensionB g adj nb c
    table g.n fun i => (nb i).any fun j => decide (j < g.n) && (adj i r j && v.get j)
  | .all r c =>
    let v := extensionB g adj nb c
    table g.n fun i => (nb i).all fun j => !(decide (j < g.n) && adj i r j) || v.get j
  | .atLeast n r c =>
    let v := extensionB g adj nb c
    table g.n fun i => n ≤ ((List.finRange g.n).filter fun j => adj i r j.val && v.get j.val).length
  | .atMost n r c =>
    let v := extensionB g adj nb c
    table g.n fun i => ((List.finRange g.n).filter fun j => adj i r j.val && v.get j.val).length ≤ n

/-- The neighbors of node i in the adjacency table: every node related to i is among them -/
def nbrs (rows : Table Row) (i : Nat) : List Nat :=
  (rows.get i).forward.map (·.1) ++ (rows.get i).backward.map (·.1)

theorem mem_nbrs {rows : Table Row} {i : Nat} {s : Role} {j : Nat} (h : related rows i s j = true) :
    j ∈ nbrs rows i := by
  simp only [related, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  simp only [nbrs, List.mem_append, List.mem_map]
  rcases h with ⟨e, he, rfl, _⟩ | ⟨e, he, rfl, _⟩
  · exact .inl ⟨e, he, rfl⟩
  · exact .inr ⟨e, he, rfl⟩

theorem any_of_sub {l : List Nat} {n : Nat} {p : Nat → Bool}
    (h : ∀ j, j < n → p j = true → j ∈ l) :
    (l.any fun j => decide (j < n) && p j) = (List.range n).any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨j, _, hlt, hp⟩; exact ⟨j, hlt, hp⟩
  · rintro ⟨j, hlt, hp⟩; exact ⟨j, h j hlt hp, hlt, hp⟩

theorem all_of_sub {l : List Nat} {n : Nat} {p q : Nat → Bool}
    (h : ∀ j, j < n → p j = true → j ∈ l) :
    (l.all fun j => !(decide (j < n) && p j) || q j) = (List.range n).all fun j => !p j || q j := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, List.mem_range]
  constructor
  · intro hl j hlt
    by_cases hp : p j = true
    · rcases hl j (h j hlt hp) with (h1 | h1) | h1
      · exact absurd hlt h1
      · exact .inl h1
      · exact .inr h1
    · exact .inl (by simpa using hp)
  · intro hr j _
    by_cases hlt : j < n
    · rcases hr j hlt with h1 | h1
      · exact .inl (.inr h1)
      · exact .inr h1
    · exact .inl (.inl hlt)

theorem extensionB_eq (R : RBox) (g : Graph) (c : Concept) :
    (extensionB g (related (adjacency R g)) (nbrs (adjacency R g)) c).get = g.holds R c := by
  have hn : ∀ i s j, related (adjacency R g) i s j = true → j ∈ nbrs (adjacency R g) i :=
    fun _ _ _ h => mem_nbrs h
  induction c with
  | ex r c ih =>
    funext i
    simp only [extensionB, table_eq, holds, ih]
    rw [any_of_sub fun j _ hp => hn i r j (Bool.and_eq_true _ _ ▸ hp).1, adjacency_eq]
  | all r c ih =>
    funext i
    simp only [extensionB, table_eq, holds, ih]
    rw [all_of_sub (q := g.holds R c) fun j _ hp => hn i r j hp, adjacency_eq]
  | _ =>
    funext i
    simp_all only [extensionB, table_eq, nodes, holds]
    all_goals simp [adjacency_eq]

def indexedCheck (K : KB) (g : Graph) : Bool :=
  let rows := adjacency K.rbox g
  let adj := related rows
  let ext := extensionB g adj (nbrs rows)
  (K.defs.all fun p =>
    let v := ext (.atom p.1)
    let w := ext p.2
    g.nodes.all fun i => v.get i == w.get i) &&
  (K.gcis.all fun p =>
    let v := ext p.1
    let w := ext p.2
    g.nodes.all fun i => !v.get i || w.get i) &&
  (K.rbox.incl.all fun p => g.nodes.all fun i => g.nodes.all fun j =>
    !adj i p.1 j || adj i p.2 j) &&
  (K.rbox.trans.all fun t => g.nodes.all fun i => g.nodes.all fun j =>
    !adj i t j || g.nodes.all fun k => !adj j t k || adj i t k) &&
  (K.rbox.inv.all fun p => g.nodes.all fun i => g.nodes.all fun j =>
    adj i p.1 j == adj j p.2 i) && checkChains K.rbox g adj && checkDisj K.rbox g adj && checkNoms g && checkVals g

private theorem swapAll (l : List α) (r : List β) (f : α → β → Bool) :
    (l.all fun x => r.all (f x)) = (r.all fun y => l.all fun x => f x y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h y hy x hx => h x hx y hy, fun h x hx y hy => h y hy x hx⟩

theorem indexedCheck_eq (K : KB) (g : Graph) : indexedCheck K g = referenceCheck K g := by
  simp only [indexedCheck, referenceCheck, checkDefs, checkGCIs, checkIncl, checkTrans, checkInv, extensionB_eq]
  rw [swapAll K.defs g.nodes, swapAll K.gcis g.nodes, adjacency_eq]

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

/-- Direct evaluation avoids materializing tables for small certificates. Inclusions whose left
side holds nowhere are skipped (v0.29): in a small model of a large ontology, most of them -/
def check (K : KB) (g : Graph) : Bool :=
  let K' := relevant K g
  if g.n < 8 then referenceCheck K' g else indexedCheck K' g

theorem check_eq (K : KB) (g : Graph) : check K g = referenceCheck K g := by
  simp only [check, indexedCheck_eq, referenceCheck_relevant, ite_self]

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
