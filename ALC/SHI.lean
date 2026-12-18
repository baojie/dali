import ALC.SH

/-!
# Tableau reasoner for SHI (v0.3): completion graph, global backtracking, inverse roles

The v0.2 `tabK` recurses one node at a time: it finishes a parent before creating its children,
and a child never goes back to modify its parent. With inverse roles this no longer works: a
∀hasParent.D on a child y requires the parent x to satisfy D as well (x is y's parent), so a
parent can gain new concepts after its children are built. This version therefore switches to
the textbook approach:

- The state is a whole **completion graph** `CG`: facts (i, C) "C is in the label of node i",
  and tree edges (i, r, j) "j is an r-successor of i".
- Each step picks one applicable rule and applies it; the ⊔ rule splits into two branches,
  with **global backtracking**.
- Tree edges can be read backwards: the ∀ rule propagates both to successors (`allF`) and to
  predecessors (`allB`), and likewise the ∀⁺ rule (`transF`, `transB`).
- Blocking becomes **equality blocking** (a node is blocked only if its label equals that of
  some ancestor): with inverse roles, subset blocking builds incorrect models.

**The soundness proof changes too**: it now uses the standard realizability invariant
(`CG.Inv`): for an interpretation I that models the knowledge base, there is a map π from graph
nodes to elements of I under which every fact and every edge holds. Every rule preserves this
invariant (for the ⊔ rule, at least one of the two branches preserves it), and a graph with a
clash is not realizable. So if the search is exhausted without finding a clash-free graph, the
input concept is unsatisfiable (`run_sound`).

**The rule finder needs no proof.** `find` only proposes what to do next (an `Act`), together
with a justification (`Why`); `exec` checks the justification and, if it does not hold, stops
and answers "unknown". Soundness depends only on `exec`, not on how `find` is written:
`run_sound` holds for every `find`. Blocking, rule order, and when to consider the graph "done"
all live in `find`, and none of it needs to be proved.

The satisfiable side works as before: the finished graph is unraveled into a finite graph
(each blocked node is folded into the ancestor that blocks it) and checked with `Graph.check`.
-/

namespace ALC
open Concept

/-! ## Completion graph -/

structure CG where
  /-- (i, C): C is in the label of node i -/
  facts : List (Nat × Concept)
  /-- (i, r, j): j is an r-successor of i -/
  edges : List (Nat × Role × Nat)
  /-- Nodes 0 … size-1 -/
  size : Nat
  deriving Inhabited

namespace CG

def has (g : CG) (i : Nat) (c : Concept) : Bool := g.facts.contains (i, c)
def hasE (g : CG) (i : Nat) (r : Role) (j : Nat) : Bool := g.edges.contains (i, r, j)

/-- Facts and edges mention only existing nodes -/
def WF (g : CG) : Prop :=
  (∀ f ∈ g.facts, f.1 < g.size) ∧ (∀ e ∈ g.edges, e.1 < g.size ∧ e.2.2 < g.size)

/-- π realizes the graph in interpretation I: every fact and every edge holds -/
def Real (I : Interp) (g : CG) (π : Nat → I.Δ) : Prop :=
  (∀ f ∈ g.facts, f.2.sem I (π f.1)) ∧ (∀ e ∈ g.edges, I.role e.2.1 (π e.1) (π e.2.2))

/-- The graph is realizable in I -/
def Inv (I : Interp) (g : CG) : Prop := g.WF ∧ ∃ π, g.Real I π

def add (g : CG) (i : Nat) (c : Concept) : CG := { g with facts := (i, c) :: g.facts }

/-- ∃r.C creates a new r-successor whose label is C plus the internalized GCIs -/
def newNode (K : KB) (g : CG) (i : Nat) (r : Role) (c : Concept) : CG where
  facts := (g.size, c) :: (K.tconc.map (g.size, ·)) ++ g.facts
  edges := (i, r, g.size) :: g.edges
  size := g.size + 1

end CG

/-! ## Rule justifications and checking -/

/-- Justification for adding concept C to node i -/
inductive Why where
  /-- C ⊓ D is on i -/
  | andL (d : Concept)
  /-- D ⊓ C is on i -/
  | andR (d : Concept)
  /-- A is on i, and C was absorbed into A -/
  | lazy (a : Concept)
  /-- Edge j —r→ i, ∀s.C is on j, and r(x, y) → s(x, y) -/
  | allF (j : Nat) (r s : Role)
  /-- Edge i —r→ j, ∀s.C is on j, and r(x, y) → s(y, x) (inverse role: propagate to the predecessor) -/
  | allB (j : Nat) (r s : Role)
  /-- C = ∀t.D: edge j —r→ i, ∀s.D is on j, r(x,y) → t(x,y), t is transitive (or the inverse of a
transitive role), and t ⊑* s -/
  | transF (j : Nat) (r t s : Role) (d : Concept)
  /-- C = ∀t.D: edge i —r→ j, ∀s.D is on j, r(x,y) → t(y,x), t is transitive (or the inverse of a
transitive role), and t ⊑* s -/
  | transB (j : Nat) (r t s : Role) (d : Concept)
  deriving Repr

def Why.ok (K : KB) (g : CG) (i : Nat) (c : Concept) : Why → Bool
  | .andL d => g.has i (c ⊓ d)
  | .andR d => g.has i (d ⊓ c)
  | .lazy a => g.has i a && (K.lazy a).contains c
  | .allF j r s => g.hasE j r i && g.has j (.all s c) && (upF K.rbox r).contains s
  | .allB j r s => g.hasE i r j && g.has j (.all s c) && (upB K.rbox r).contains s
  | .transF j r t s d => c == .all t d && g.hasE j r i && g.has j (.all s d) &&
      (transAll K.rbox).contains t && (upF K.rbox r).contains t && (upF K.rbox t).contains s
  | .transB j r t s d => c == .all t d && g.hasE i r j && g.has j (.all s d) &&
      (transAll K.rbox).contains t && (upB K.rbox r).contains t && (upF K.rbox t).contains s

/-- The next step proposed by the reasoner -/
inductive Act where
  | add (i : Nat) (c : Concept) (w : Why)
  /-- C ⊔ D is on i: split into two branches -/
  | br (i : Nat) (c d : Concept)
  /-- ∃r.C is on i: create a new successor -/
  | new (i : Nat) (r : Role) (c : Concept)
  /-- ⊥ is on i -/
  | clashBot (i : Nat)
  /-- Both C and ¬C are on i -/
  | clash (i : Nat) (c : Concept)
  /-- No rule is applicable -/
  | done
  deriving Repr

inductive Out where
  | clash
  | one (g : CG)
  | two (g1 g2 : CG)
  | done
  /-- The proposed justification does not hold -/
  | bad

/-- Check and execute one step -/
def exec (K : KB) (g : CG) : Act → Out
  | .add i c w => if i < g.size ∧ w.ok K g i c = true then .one (g.add i c) else .bad
  | .br i c d => if i < g.size ∧ g.has i (c ⊔ d) = true then .two (g.add i c) (g.add i d) else .bad
  | .new i r c => if i < g.size ∧ g.has i (.ex r c) = true then .one (g.newNode K i r c) else .bad
  | .clashBot i => if g.has i .bot = true then .clash else .bad
  | .clash i c => if g.has i c = true ∧ g.has i (∼c) = true then .clash else .bad
  | .done => .done

/-- Still realizable after one step: a clash is impossible, a single result preserves the
invariant, and of two branches at least one preserves it -/
def Out.Good (I : Interp) : Out → Prop
  | .clash => False
  | .one g => g.Inv I
  | .two g1 g2 => g1.Inv I ∨ g2.Inv I
  | .done => True
  | .bad => True

/-! ## Soundness -/

section Sound
variable {K : KB} {I : Interp}

theorem CG.has_mem {g : CG} {i c} (h : g.has i c = true) : (i, c) ∈ g.facts := by
  simpa [CG.has] using h

theorem CG.hasE_mem {g : CG} {i r j} (h : g.hasE i r j = true) : (i, r, j) ∈ g.edges := by
  simpa [CG.hasE] using h

theorem why_sound (hI : K.Models I) {g : CG} {π : Nat → I.Δ} (hg : g.Real I π) {i : Nat}
    {c : Concept} (w : Why) (h : w.ok K g i c = true) : c.sem I (π i) := by
  have hf := fun {k e} (h : g.has k e = true) => hg.1 _ (CG.has_mem h)
  have he := fun {k r l} (h : g.hasE k r l = true) => hg.2 _ (CG.hasE_mem h)
  cases w with
  | andL d => exact (hf h).1
  | andR d => exact (hf h).2
  | lazy a =>
    simp only [Why.ok, Bool.and_eq_true, List.contains_iff_mem] at h
    exact lazy_sound hI (π i) a (hf h.1) c h.2
  | allF j r s =>
    simp only [Why.ok, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact hf h2 _ (upF_sound hI.2.2 h3 _ _ (he h1))
  | allB j r s =>
    simp only [Why.ok, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact hf h2 _ (upB_sound hI.2.2 h3 _ _ (he h1))
  | transF j r t s d =>
    simp only [Why.ok, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, ht⟩, hrt⟩, hts⟩ := h
    intro z hz
    have hji : I.role t (π j) (π i) := upF_sound hI.2.2 hrt _ _ (he h1)
    exact hf h2 z (upF_sound hI.2.2 hts _ _ (transAll_sound hI.2.2 ht _ _ _ hji hz))
  | transB j r t s d =>
    simp only [Why.ok, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, ht⟩, hrt⟩, hts⟩ := h
    intro z hz
    have hji : I.role t (π j) (π i) := upB_sound hI.2.2 hrt _ _ (he h1)
    exact hf h2 z (upF_sound hI.2.2 hts _ _ (transAll_sound hI.2.2 ht _ _ _ hji hz))

theorem add_inv {g : CG} {i c} (hi : i < g.size) (hg : g.WF) {π : Nat → I.Δ} (hr : g.Real I π)
    (hc : c.sem I (π i)) : (g.add i c).Inv I := by
  refine ⟨⟨?_, hg.2⟩, π, ?_, hr.2⟩
  · intro f hf
    simp only [CG.add, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hi
    · exact hg.1 f hf
  · intro f hf
    simp only [CG.add, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hc
    · exact hr.1 f hf

theorem newNode_inv (hI : K.Models I) {g : CG} {i r c} (hi : i < g.size) (hg : g.WF)
    {π : Nat → I.Δ} (hr : g.Real I π) (hex : (Concept.ex r c).sem I (π i)) :
    (g.newNode K i r c).Inv I := by
  obtain ⟨y, hry, hy⟩ := hex
  have keep : ∀ k, k < g.size → (fun k => if k = g.size then y else π k) k = π k := by
    intro k hk; simp [Nat.ne_of_lt hk]
  refine ⟨⟨?_, ?_⟩, fun k => if k = g.size then y else π k, ?_, ?_⟩
  · intro f hf
    simp only [CG.newNode, List.mem_cons, List.mem_append, List.mem_map] at hf
    rcases hf with (rfl | ⟨e, _, rfl⟩) | hf
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hg.1 f hf)
  · intro e he
    simp only [CG.newNode, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨Nat.lt_succ_of_lt hi, Nat.lt_succ_self _⟩
    · exact ⟨Nat.lt_succ_of_lt (hg.2 e he).1, Nat.lt_succ_of_lt (hg.2 e he).2⟩
  · intro f hf
    simp only [CG.newNode, List.mem_cons, List.mem_append, List.mem_map] at hf
    rcases hf with (rfl | ⟨e, he, rfl⟩) | hf
    · simpa using hy
    · simpa using tconc_sound hI y e he
    · rw [keep _ (hg.1 f hf)]; exact hr.1 f hf
  · intro e he
    simp only [CG.newNode, List.mem_cons] at he
    rcases he with rfl | he
    · simp only [Nat.ne_of_lt hi, ite_false, ite_true]; exact hry
    · rw [keep _ (hg.2 e he).1, keep _ (hg.2 e he).2]; exact hr.2 e he

theorem exec_sound (hI : K.Models I) {g : CG} (a : Act) (hg : g.Inv I) : (exec K g a).Good I := by
  obtain ⟨hw, π, hr⟩ := hg
  cases a with
  | add i c w =>
    simp only [exec]; split
    · rename_i h; exact add_inv h.1 hw hr (why_sound hI hr w h.2)
    · trivial
  | br i c d =>
    simp only [exec]; split
    · rename_i h
      rcases hr.1 _ (CG.has_mem h.2) with hc | hd
      · exact .inl (add_inv h.1 hw hr hc)
      · exact .inr (add_inv h.1 hw hr hd)
    · trivial
  | new i r c =>
    simp only [exec]; split
    · rename_i h; exact newNode_inv hI h.1 hw hr (hr.1 _ (CG.has_mem h.2))
    · trivial
  | clashBot i =>
    simp only [exec]; split
    · rename_i h; exact hr.1 _ (CG.has_mem h)
    · trivial
  | clash i c =>
    simp only [exec]; split
    · rename_i h; exact hr.1 _ (CG.has_mem h.2) (hr.1 _ (CG.has_mem h.1))
    · trivial
  | done => trivial

end Sound

/-! ## Search -/

inductive GRes where
  | unsat
  | sat (g : CG)
  | unknown
  deriving Inhabited

/-- `find` proposes the next step; ⊔ splits into two branches, and the right branch is tried
only if the left one is unsatisfiable -/
def run (K : KB) (find : CG → Act) : Nat → CG → GRes
  | 0, _ => .unknown
  | n+1, g => match exec K g (find g) with
    | .clash => .unsat
    | .one g' => run K find n g'
    | .two g1 g2 => match run K find n g1 with
      | .unsat => run K find n g2
      | r => r
    | .done => .sat g
    | .bad => .unknown

/-- If the search says "unsatisfiable", the graph is not realizable; this holds for every `find` -/
theorem run_sound {K : KB} {I : Interp} (hI : K.Models I) (find : CG → Act) :
    ∀ n g, run K find n g = .unsat → ¬ g.Inv I := by
  intro n
  induction n with
  | zero => intro g h; simp [run] at h
  | succ n ih =>
    intro g h hg
    have hgood := exec_sound hI (find g) hg
    simp only [run] at h
    revert h hgood
    cases exec K g (find g) with
    | clash => intro _ h; exact h
    | one g' => intro h hgood; exact ih g' h hgood
    | two g1 g2 =>
      intro h hgood
      dsimp only at h
      cases h1 : run K find n g1 with
      | unsat =>
        rw [h1] at h
        rcases hgood with hg1 | hg2
        · exact ih g1 h1 hg1
        · exact ih g2 h hg2
      | sat _ => rw [h1] at h; simp at h
      | unknown => rw [h1] at h; simp at h
    | done => intro h; simp at h
    | bad => intro h; simp at h

/-! ## Rule finder (no proof needed) -/

inductive BSt where
  | live
  /-- Blocked by ancestor w -/
  | blocked (w : Nat)
  /-- An ancestor is blocked: the whole subtree is discarded -/
  | gone
  deriving Inhabited, BEq

/-- Index rebuilt from the fact list at every step -/
structure View where
  lab : Array (List Concept)
  par : Array (Option (Nat × Role))
  kids : Array (List (Role × Nat))
  st : Array BSt

def setEq (a b : List Concept) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- Equality blocking: search upward from p for an ancestor whose label equals l -/
def ancBlock (lab : Array (List Concept)) (par : Array (Option (Nat × Role))) (l : List Concept) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, p =>
    if setEq lab[p]! l then some p
    else match par[p]! with
      | some (q, _) => ancBlock lab par l n q
      | none => none

def CG.view (g : CG) : View :=
  let lab := g.facts.foldl (fun a f => a.modify f.1 (f.2 :: ·)) (Array.replicate g.size [])
  let par := g.edges.foldl (fun a e => a.set! e.2.2 (some (e.1, e.2.1))) (Array.replicate g.size none)
  let kids := g.edges.foldl (fun a e => a.modify e.1 ((e.2.1, e.2.2) :: ·)) (Array.replicate g.size [])
  -- Nodes are numbered in creation order, so a parent always comes first
  let st := (List.range g.size).foldl (fun st j =>
    st.push <| match par[j]! with
      | none => .live
      | some (p, _) => match st[p]! with
        | .live => match ancBlock lab par lab[j]! (j + 1) p with
          | some w => .blocked w
          | none => .live
        | _ => .gone) #[]
  { lab, par, kids, st }

def findAct (K : KB) (g : CG) : Act :=
  let v := g.view
  let R := K.rbox
  let nodes := List.range g.size
  let live (i : Nat) : Bool := v.st[i]! != .gone
  let isLive (i : Nat) : Bool := v.st[i]! == .live
  -- 1. Clashes
  let clash := nodes.findSome? fun i =>
    let L := v.lab[i]!
    if L.contains .bot then some (Act.clashBot i)
    else L.findSome? fun
      | .neg a => if L.contains a then some (Act.clash i a) else none
      | _ => none
  -- 2. Non-branching rules
  let det := nodes.findSome? fun i =>
    if !live i then none else
    let L := v.lab[i]!
    let loc := L.findSome? fun
      | .and a b =>
        if !L.contains a then some (Act.add i a (.andL b))
        else if !L.contains b then some (Act.add i b (.andR a)) else none
      | c => (K.lazy c).findSome? fun e => if L.contains e then none else some (Act.add i e (.lazy c))
    let fromPar := match v.par[i]! with
      | none => none
      | some (p, r) => v.lab[p]!.findSome? fun
        | .all s d =>
          (if (upF R r).contains s && !L.contains d then some (Act.add i d (.allF p r s)) else none) <|>
          (transAll R).findSome? fun t =>
            if (upF R r).contains t && (upF R t).contains s && !L.contains (.all t d)
            then some (Act.add i (.all t d) (.transF p r t s d)) else none
        | _ => none
    let fromKids := v.kids[i]!.findSome? fun (r, j) =>
      if !live j then none else v.lab[j]!.findSome? fun
        | .all s d =>
          (if (upB R r).contains s && !L.contains d then some (Act.add i d (.allB j r s)) else none) <|>
          (transAll R).findSome? fun t =>
            if (upB R r).contains t && (upF R t).contains s && !L.contains (.all t d)
            then some (Act.add i (.all t d) (.transB j r t s d)) else none
        | _ => none
    loc <|> fromPar <|> fromKids
  -- 3. ⊔
  let ors := nodes.findSome? fun i =>
    if !live i then none else
    let L := v.lab[i]!
    L.findSome? fun
      | .or a b => if L.contains a || L.contains b then none else some (Act.br i a b)
      | _ => none
  -- 4. ∃: only on unblocked nodes; do not create a successor if a suitable child or parent already exists
  let exs := nodes.findSome? fun i =>
    if !isLive i then none else
    let L := v.lab[i]!
    L.findSome? fun
      | .ex r c =>
        let byKid := v.kids[i]!.any fun (r', j) => r' == r && v.lab[j]!.contains c
        let byPar := match v.par[i]! with
          | some (p, r') => (upB R r').contains r && v.lab[p]!.contains c
          | none => false
        if byKid || byPar then none else some (Act.new i r c)
      | _ => none
  (clash <|> det <|> ors <|> exs).getD .done

/-! ## Unraveling the finished graph into a model graph -/

def CG.toGraph (g : CG) : Graph :=
  let v := g.view
  let keep := (List.range g.size).filter fun i => v.st[i]! == .live
  let idx : Array (Option Nat) := keep.zipIdx.foldl (fun a (i, k) => a.set! i (some k))
    (Array.replicate g.size none)
  let tgt (j : Nat) : Option Nat := match v.st[j]! with
    | .live => idx[j]!
    | .blocked w => idx[w]!
    | .gone => none
  let edges := g.edges.filterMap fun (p, r, j) =>
    match idx[p]!, tgt j with
    | some a, some b => some (a, r, b)
    | _, _ => none
  { labels := (keep.map fun i => posAtoms v.lab[i]!).toArray, edges := edges.reverse }

/-! ## Public interface -/

def CG.init (K : KB) (c : Concept) : CG where
  facts := (0, nnf c) :: K.tconc.map (0, ·)
  edges := []
  size := 1

theorem CG.init_inv {K : KB} {I : Interp} (hI : K.Models I) {c : Concept} {x : I.Δ}
    (hc : c.sem I x) : (CG.init K c).Inv I := by
  refine ⟨⟨?_, by simp [CG.init]⟩, fun _ => x, ?_, by simp [CG.init]⟩
  · intro f hf
    simp only [CG.init, List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | ⟨e, _, rfl⟩ <;> exact Nat.zero_lt_one
  · intro f hf
    simp only [CG.init, List.mem_cons, List.mem_map] at hf
    rcases hf with rfl | ⟨e, he, rfl⟩
    · exact (nnf_sem I c x).2 hc
    · exact tconc_sound hI x e he

def isSatI (K : KB) (c : Concept) (fuel : Nat := defaultFuel) : KVerdict K c :=
  match h : run K (findAct K) fuel (CG.init K c) with
  | .unsat => .unsat fun ⟨_, hI, _, hc⟩ => run_sound hI (findAct K) _ _ h (CG.init_inv hI hc)
  | .sat t =>
    let g0 := t.toGraph
    let g := fixDefs K.rbox K.defs (K.defs.length + 1) (transClose K.rbox (g0.n + 1) g0)
    if hr : 0 < g.n then
      if hc : (g.holds K.rbox c 0 && Graph.check K g) = true then
        .sat g 0 (by
          simp only [Bool.and_eq_true] at hc
          exact ⟨_, Graph.check_sound K g hc.2, ⟨0, hr⟩, (Graph.holds_iff _ _ c ⟨0, hr⟩).1 hc.1⟩)
      else .unknown "the model built by the reasoner failed the check (a reasoner bug, or cyclic definitions)"
    else .unknown "the model built by the reasoner has no root node (a reasoner bug)"
  | .unknown => .unknown "out of fuel, or the reasoner proposed an invalid step"

def isSubI (K : KB) (c d : Concept) (fuel : Nat := defaultFuel) : KSubVerdict K c d :=
  match isSatI K (c ⊓ ∼d) fuel with
  | .unsat h => .yes ((KB.sub_iff K c d).2 h)
  | .sat g root h => .no g root fun hs => (KB.sub_iff K c d).1 hs h
  | .unknown why => .unknown why

end ALC
