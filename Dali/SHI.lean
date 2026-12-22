import Dali.Absorb

/-!
# Completion-graph tableau: SHI (v0.3) and SHIQ (v0.4)

The v0.2 `tabK` recurses one node at a time: it finishes a parent before creating its children,
and a child never goes back to modify its parent. With inverse roles this no longer works: a
∀hasParent.D on a child y requires the parent x to satisfy D as well (x is y's parent), so a
parent can gain new concepts after its children are built. v0.3 therefore switches to the
textbook approach:

- The state is a whole **completion graph** `CG`: facts (i, C) "C is in the label of node i",
  and edges (i, r, j) "r(i, j)".
- Each step picks one applicable rule and applies it; the ⊔ rule splits into two branches,
  with **global backtracking**.
- Edges can be read backwards: the ∀ rule propagates both to successors (`allF`) and to
  predecessors (`allB`), and likewise the ∀⁺ rule (`transF`, `transB`).
- Blocking is **equality blocking** (a node is blocked only if its label equals that of some
  ancestor): with inverse roles, subset blocking builds incorrect models.

v0.4 adds the number restrictions ≥n r.C and ≤n r.C (Q):

- The completion graph gets an inequality list `neq`: (i, j) means i and j are distinct elements.
- The ≥ rule creates n successors at once and records them as pairwise distinct (`geNodes`).
- The ≤ rule: if more than n r-neighbors belong to C, pick two not recorded as distinct and
  **split into two branches**: merge them (`mergeInto`) or record them as distinct.
- The choose rule: if ≤n r.C is on x, every r-neighbor of x must first be decided to belong to
  C or to ¬C; this also splits into two branches.
- One more kind of clash: n+1 pairwise-distinct r-neighbors belong to C, yet ≤n r.C holds
  (pigeonhole principle).
- Blocking becomes **pairwise blocking** (the labels of a node and its parent, and the edges
  between them, must all match those of some ancestor pair).

**Soundness** is proved with the standard realizability invariant (`CG.Inv`): for an
interpretation I that models the knowledge base, there is a map π from graph nodes to elements
of I under which every fact, every edge and every inequality holds. Every rule preserves this
invariant (for branching rules, at least one of the two branches preserves it), and a graph
with a clash is not realizable. So if the search is exhausted without finding a clash-free
graph, the input concept is unsatisfiable (`run_sound`). Merging is easy to justify: when
π a = π b, whatever holds of b still holds when copied onto a; when π a ≠ π b, the inequality
recorded in the other branch holds too.

**The rule finder needs no proof.** `findAct` only proposes what to do next (an `Act`),
together with a justification (`Why`); `exec` checks the justification and, if it does not
hold, stops and answers "unknown". Soundness depends only on `exec`, not on how the
rule-finding function is written: `run_sound` holds for every `find`. Blocking, rule order,
which nodes to merge, and when to consider the graph "done" all live in `findAct`, and none of
it needs to be proved.

The satisfiable side works as before: the finished graph is unraveled into a finite graph
(each blocked node is folded into the ancestor that blocks it) and checked with `Graph.check`.
SHIQ lacks the finite model property (some concepts have only infinite models); in that case
the unraveled graph fails the check and the reasoner honestly answers "unknown".
-/

namespace Dali
open Concept

/-! ## Completion graph -/

structure CG where
  /-- (i, C): C is in the label of node i -/
  facts : List (Nat × Concept)
  /-- (i, r, j): r(i, j) -/
  edges : List (Nat × Role × Nat)
  /-- (i, j): i and j are distinct elements (v0.4) -/
  neq : List (Nat × Nat) := []
  /-- Nodes 0 … size-1 -/
  size : Nat
  /-- Tree parent-child pairs (parent, child): used only by the rule finder (blocking); no semantics -/
  tree : List (Nat × Nat) := []
  /-- Nodes merged away: used only by the rule finder; no semantics -/
  dead : List Nat := []
  /-- Internal names for NN witnesses. They are search metadata, never KB names. -/
  roots : List Nat := []
  deriving Inhabited

namespace CG

def has (g : CG) (i : Nat) (c : Concept) : Bool := g.facts.contains (i, c)
def hasE (g : CG) (i : Nat) (r : Role) (j : Nat) : Bool := g.edges.contains (i, r, j)
def isNeq (g : CG) (a b : Nat) : Bool := g.neq.contains (a, b) || g.neq.contains (b, a)

/-- y is an r-neighbor of i: there is an edge i —s→ y with s(x,y) → r(x,y), or an edge y —s→ i
with s(x,y) → r(y,x) -/
def nbr (R : RBox) (g : CG) (i : Nat) (r : Role) (y : Nat) : Bool :=
  g.edges.any (fun e => e.1 == i && e.2.2 == y && (upF R e.2.1).contains r) ||
  g.edges.any (fun e => e.1 == y && e.2.2 == i && (upB R e.2.1).contains r)

/-- The nodes in the list are pairwise recorded as distinct -/
def pairNeq (g : CG) : List Nat → Bool
  | [] => true
  | y :: ys => ys.all (g.isNeq y ·) && g.pairNeq ys

/-- Facts, edges and inequalities mention only existing nodes -/
def WF (g : CG) : Prop :=
  (∀ f ∈ g.facts, f.1 < g.size) ∧ (∀ e ∈ g.edges, e.1 < g.size ∧ e.2.2 < g.size) ∧
  (∀ p ∈ g.neq, p.1 < g.size ∧ p.2 < g.size)

/-- π realizes the graph in interpretation I: every fact, edge and inequality holds -/
def Real (I : Interp) (g : CG) (π : Nat → I.Δ) : Prop :=
  (∀ f ∈ g.facts, f.2.sem I (π f.1)) ∧ (∀ e ∈ g.edges, I.role e.2.1 (π e.1) (π e.2.2)) ∧
  (∀ p ∈ g.neq, π p.1 ≠ π p.2)

/-- The graph is realizable in I -/
def Inv (I : Interp) (g : CG) : Prop := g.WF ∧ ∃ π, g.Real I π

def add (g : CG) (i : Nat) (c : Concept) : CG := { g with facts := (i, c) :: g.facts }

/-- r(i, j) follows from the facts, edges and role box (v0.13) -/
def addEdge (g : CG) (i : Nat) (r : Role) (j : Nat) : CG := { g with edges := (i, r, j) :: g.edges }

/-- ys are the successive nodes of an rs-path that starts at x -/
def path (R : RBox) (g : CG) (x : Nat) : List Role → List Nat → Bool
  | [], [] => true
  | r :: rs, y :: ys => g.nbr R x r y && path R g y rs ys
  | _, _ => false

/-- Where a path starting at x ends -/
def pathEnd (x : Nat) : List Nat → Nat
  | [] => x
  | y :: ys => pathEnd y ys

def addNeq (g : CG) (a b : Nat) : CG := { g with neq := (a, b) :: g.neq }

/-- ∃r.C creates a new r-successor whose label is C plus the internalized GCIs -/
def newNode (T : TB) (g : CG) (i : Nat) (r : Role) (c : Concept) : CG :=
  { g with
    facts := (g.size, c) :: (T.gci.map (g.size, ·)) ++ g.facts
    edges := (i, r, g.size) :: g.edges
    size := g.size + 1
    tree := (i, g.size) :: g.tree }

def named (g : CG) (i : Nat) : Bool :=
  g.roots.contains i || g.facts.any fun f => f.1 == i && match f.2 with
    | .nom _ => true
    | _ => false

/-- Does an unnamed (blockable) node satisfying c point at i? Only then can the NN rule apply.
Without this guard every generated successor of a named node could become an unblockable root,
whose own successors would become roots again, without end. Roles are not compared here:
the test only selects search metadata, and roots generated below a root have a named predecessor. -/
def blockablePred (g : CG) (i : Nat) (c : Concept) : Bool :=
  g.edges.any fun e => e.2.2 == i && !g.dead.contains e.1 && !g.named e.1 && g.has e.1 c

/-- ≥n r.C creates n new, pairwise-distinct r-successors -/
def geNodes (T : TB) (g : CG) (i n : Nat) (r : Role) (c : Concept) : CG :=
  let ks := List.range' g.size n
  { g with
    facts := ks.flatMap (fun k => (k, c) :: T.gci.map (k, ·)) ++ g.facts
    edges := ks.map (fun k => (i, r, k)) ++ g.edges
    neq := ks.flatMap (fun k => (ks.filter (k < ·)).map (k, ·)) ++ g.neq
    size := g.size + n
    tree := ks.map (i, ·) ++ g.tree
    roots := if g.has i (.atMost n r c) && g.named i && g.blockablePred i c then ks ++ g.roots else g.roots }

/-- Renaming used in a merge: replace b by a -/
def ren (b a k : Nat) : Nat := if k = b then a else k

/-- Merge b into a: copy b's facts, edges and inequalities onto a, and mark b as merged away -/
def mergeInto (g : CG) (a b : Nat) : CG :=
  { g with
    facts := (g.facts.filter (·.1 == b)).map (fun f => (a, f.2)) ++ g.facts
    edges := (g.edges.filter fun e => e.1 == b || e.2.2 == b).map
      (fun e => (ren b a e.1, e.2.1, ren b a e.2.2)) ++ g.edges
    neq := (g.neq.filter fun p => p.1 == b || p.2 == b).map (fun p => (ren b a p.1, ren b a p.2)) ++ g.neq
    dead := b :: g.dead
    roots := if g.roots.contains b then a :: g.roots else g.roots }

end CG

/-! ## Rule justifications and checking -/

/-- Justification for adding concept C to node i -/
inductive Why where
  /-- C ⊓ D is on i -/
  | andL (d : Concept)
  /-- D ⊓ C is on i -/
  | andR (d : Concept)
  /-- A (or ¬A, or {a}) is on i, and C was absorbed into it -/
  | lazy (a : Concept)
  /-- y is an r-neighbor of i, and C was absorbed into the domain of r (v0.6) -/
  | dom (y : Nat) (r : Role)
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

def Why.ok (K : KB) (T : TB) (g : CG) (i : Nat) (c : Concept) : Why → Bool
  | .andL d => g.has i (c ⊓ d)
  | .andR d => g.has i (d ⊓ c)
  | .lazy a => g.has i a && (T.lazy a).contains c
  | .dom y r => g.nbr K.rbox i r y && (T.domOf r).contains c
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
  /-- The same split, trying d first (v0.18) -/
  | brR (i : Nat) (c d : Concept)
  /-- ∃r.C is on i: create a new successor -/
  | new (i : Nat) (r : Role) (c : Concept)
  /-- ≥n r.C is on i: create n new, pairwise-distinct successors -/
  | ge (i n : Nat) (r : Role) (c : Concept)
  /-- Decide C or ¬C on i: split into two branches -/
  | choose (i : Nat) (c : Concept)
  /-- Are a and b the same element or different ones? Split into two branches (merge b into a,
or record them as distinct) -/
  | merge (a b : Nat)
  /-- Both a and b have {o} in their labels: they are the same element, so merge directly (v0.5) -/
  | nomMerge (a b : Nat) (o : String)
  /-- ys is an rs-path from x, and rs ⊑ t is a role chain, or rs = [t, t] with t transitive:
add the edge from x to the end of the path (v0.13) -/
  | chain (x : Nat) (rs : List Role) (t : Role) (ys : List Nat)
  /-- ∃r.Self is on i: add the edge from i to itself (v0.14) -/
  | selfEdge (i : Nat) (r : Role)
  /-- ¬∃r.Self is on i, and i is its own r-neighbor (v0.14) -/
  | clashSelf (i : Nat) (r : Role)
  /-- j is both an r- and an s-neighbor of i, and r and s are disjoint (v0.14) -/
  | clashDisj (i j : Nat) (r s : Role)
  /-- The data literals ls are all on i, one of them is positive, and they contradict each other (v0.15) -/
  | clashData (i : Nat) (ls : List DLit)
  /-- Both a and b stand for the data value v: they are the same element (v0.15) -/
  | valMerge (a b : Nat) (v : Value)
  /-- ⊥ is on i -/
  | clashBot (i : Nat)
  /-- Both C and ¬C are on i -/
  | clash (i : Nat) (c : Concept)
  /-- i is recorded as distinct from itself -/
  | clashNeq (i : Nat)
  /-- ≤n r.C is on i, and ys are more than n pairwise-distinct r-neighbors of i that belong to C -/
  | clashLe (i n : Nat) (r : Role) (c : Concept) (ys : List Nat)
  /-- No rule is applicable -/
  | done
  deriving Repr

/-- The concept a data literal stands for -/
def DLit.concept (l : DLit) : Concept := if l.1 then .data l.2 else ∼(.data l.2)

inductive Out where
  | clash
  | one (g : CG)
  | two (g1 g2 : CG)
  | done
  /-- The proposed justification does not hold -/
  | bad

/-- Check and execute one step -/
def exec (K : KB) (T : TB) (g : CG) : Act → Out
  | .add i c w => if i < g.size ∧ w.ok K T g i c = true then .one (g.add i c) else .bad
  | .br i c d => if i < g.size ∧ g.has i (c ⊔ d) = true then .two (g.add i c) (g.add i d) else .bad
  | .new i r c => if i < g.size ∧ g.has i (.ex r c) = true then .one (g.newNode T i r c) else .bad
  | .ge i n r c =>
    if i < g.size ∧ g.has i (.atLeast n r c) = true then .one (g.geNodes T i n r c) else .bad
  | .brR i c d => if i < g.size ∧ g.has i (c ⊔ d) = true then .two (g.add i d) (g.add i c) else .bad
  | .choose i c => if i < g.size then .two (g.add i c) (g.add i (nnf (∼c))) else .bad
  | .merge a b => if a < g.size ∧ b < g.size then .two (g.mergeInto a b) (g.addNeq a b) else .bad
  | .nomMerge a b o =>
    if a < g.size ∧ b < g.size ∧ g.has a (.nom o) = true ∧ g.has b (.nom o) = true
    then .one (g.mergeInto a b) else .bad
  | .chain x rs t ys =>
    if x < g.size ∧ CG.pathEnd x ys < g.size ∧ g.path K.rbox x rs ys = true ∧
      (K.rbox.chains.contains (rs, t) || (rs == [t, t] && (transAll K.rbox).contains t)) = true
    then .one (g.addEdge x t (CG.pathEnd x ys)) else .bad
  | .selfEdge i r =>
    if i < g.size ∧ g.has i (.self r) = true then .one (g.addEdge i r i) else .bad
  | .clashSelf i r =>
    if g.has i (∼(.self r)) = true ∧ g.nbr K.rbox i r i = true then .clash else .bad
  | .clashDisj i j r s =>
    if K.rbox.disj.contains (r, s) = true ∧ g.nbr K.rbox i r j = true ∧ g.nbr K.rbox i s j = true
    then .clash else .bad
  | .clashData i ls =>
    if ls.all (fun l => g.has i (DLit.concept l)) = true ∧ ls.any (·.1) = true ∧ refute ls = true
    then .clash else .bad
  | .valMerge a b v =>
    if a < g.size ∧ b < g.size ∧ g.has a (.data (.value v)) = true ∧ g.has b (.data (.value v)) = true
    then .one (g.mergeInto a b) else .bad
  | .clashBot i => if g.has i .bot = true then .clash else .bad
  | .clash i c => if g.has i c = true ∧ g.has i (∼c) = true then .clash else .bad
  | .clashNeq i => if g.neq.contains (i, i) = true then .clash else .bad
  | .clashLe i n r c ys =>
    if g.has i (.atMost n r c) = true ∧ n < ys.length ∧
      ys.all (fun y => g.has y c && g.nbr K.rbox i r y) = true ∧ g.pairNeq ys = true
    then .clash else .bad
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
variable {K : KB} {T : TB} {I : Interp}

theorem CG.has_mem {g : CG} {i c} (h : g.has i c = true) : (i, c) ∈ g.facts := by
  simpa [CG.has] using h

theorem CG.hasE_mem {g : CG} {i r j} (h : g.hasE i r j = true) : (i, r, j) ∈ g.edges := by
  simpa [CG.hasE] using h

theorem nbr_sound (hI : K.Models I) {g : CG} {π : Nat → I.Δ} (hg : g.Real I π) {i r y}
    (h : g.nbr K.rbox i r y = true) : I.role r (π i) (π y) := by
  simp only [CG.nbr, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] at h
  rcases h with ⟨e, he, ⟨h1, h2⟩, h3⟩ | ⟨e, he, ⟨h1, h2⟩, h3⟩
  · have := hg.2.1 e he; rw [h1, h2] at this; exact upF_sound hI.2.2.1 h3 _ _ this
  · have := hg.2.1 e he; rw [h1, h2] at this; exact upB_sound hI.2.2.1 h3 _ _ this

theorem why_sound (hI : K.Models I) (hT : T.Sound I) {g : CG} {π : Nat → I.Δ} (hg : g.Real I π)
    {i : Nat} {c : Concept} (w : Why) (h : w.ok K T g i c = true) : c.sem I (π i) := by
  have hf := fun {k e} (h : g.has k e = true) => hg.1 _ (CG.has_mem h)
  have he := fun {k r l} (h : g.hasE k r l = true) => hg.2.1 _ (CG.hasE_mem h)
  cases w with
  | andL d => exact (hf h).1
  | andR d => exact (hf h).2
  | lazy a =>
    simp only [Why.ok, Bool.and_eq_true, List.contains_iff_mem] at h
    exact TB.lazy_sound hT (hf h.1) c h.2
  | dom y r =>
    simp only [Why.ok, Bool.and_eq_true, List.contains_iff_mem] at h
    exact TB.domOf_sound hT (nbr_sound hI hg h.1) c h.2
  | allF j r s =>
    simp only [Why.ok, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact hf h2 _ (upF_sound hI.2.2.1 h3 _ _ (he h1))
  | allB j r s =>
    simp only [Why.ok, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact hf h2 _ (upB_sound hI.2.2.1 h3 _ _ (he h1))
  | transF j r t s d =>
    simp only [Why.ok, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, ht⟩, hrt⟩, hts⟩ := h
    intro z hz
    have hji : I.role t (π j) (π i) := upF_sound hI.2.2.1 hrt _ _ (he h1)
    exact hf h2 z (upF_sound hI.2.2.1 hts _ _ (transAll_sound hI.2.2.1 ht _ _ _ hji hz))
  | transB j r t s d =>
    simp only [Why.ok, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, ht⟩, hrt⟩, hts⟩ := h
    intro z hz
    have hji : I.role t (π j) (π i) := upB_sound hI.2.2.1 hrt _ _ (he h1)
    exact hf h2 z (upF_sound hI.2.2.1 hts _ _ (transAll_sound hI.2.2.1 ht _ _ _ hji hz))

theorem pairNeq_nodup {g : CG} {π : Nat → I.Δ} (hg : g.Real I π) :
    ∀ ys, g.pairNeq ys = true → (ys.map π).Nodup := by
  intro ys
  induction ys with
  | nil => intro _; simp
  | cons y ys ih =>
    intro h
    simp only [CG.pairNeq, Bool.and_eq_true, List.all_eq_true] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2⟩
    obtain ⟨z, hz, hzy⟩ := List.mem_map.1 hm
    have := h.1 z hz
    simp only [CG.isNeq, Bool.or_eq_true, List.contains_iff_mem] at this
    rcases this with h' | h'
    · exact hg.2.2 _ h' hzy.symm
    · exact hg.2.2 _ h' hzy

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

theorem addNeq_inv {g : CG} {a b} (ha : a < g.size) (hb : b < g.size) (hg : g.WF) {π : Nat → I.Δ}
    (hr : g.Real I π) (hne : π a ≠ π b) : (g.addNeq a b).Inv I := by
  refine ⟨⟨hg.1, hg.2.1, ?_⟩, π, hr.1, hr.2.1, ?_⟩
  · intro p hp
    simp only [CG.addNeq, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨ha, hb⟩
    · exact hg.2.2 p hp
  · intro p hp
    simp only [CG.addNeq, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hne
    · exact hr.2.2 p hp

theorem addEdge_inv {g : CG} {i r j} (hi : i < g.size) (hj : j < g.size) (hg : g.WF)
    {π : Nat → I.Δ} (hr : g.Real I π) (h : I.role r (π i) (π j)) : (g.addEdge i r j).Inv I := by
  refine ⟨⟨hg.1, ?_, hg.2.2⟩, π, hr.1, ?_, hr.2.2⟩ <;> intro e he <;>
    simp only [CG.addEdge, List.mem_cons] at he <;> rcases he with rfl | he
  · exact ⟨hi, hj⟩
  · exact hg.2.1 e he
  · exact h
  · exact hr.2.1 e he

theorem path_sound (hI : K.Models I) {g : CG} {π : Nat → I.Δ} (hg : g.Real I π) :
    ∀ rs x ys, g.path K.rbox x rs ys = true → KB.Path I.role rs (π x) (π (CG.pathEnd x ys)) := by
  intro rs
  induction rs with
  | nil => intro x ys h; cases ys <;> simp_all [CG.path, CG.pathEnd, KB.Path]
  | cons r rs ih =>
    intro x ys h
    cases ys with
    | nil => simp [CG.path] at h
    | cons y ys =>
      simp only [CG.path, Bool.and_eq_true] at h
      exact ⟨π y, nbr_sound hI hg h.1, ih y ys h.2⟩

theorem newNode_inv (hT : T.Sound I) {g : CG} {i r c} (hi : i < g.size) (hg : g.WF)
    {π : Nat → I.Δ} (hr : g.Real I π) (hex : (Concept.ex r c).sem I (π i)) :
    (g.newNode T i r c).Inv I := by
  obtain ⟨y, hry, hy⟩ := hex
  have keep : ∀ k, k < g.size → (fun k => if k = g.size then y else π k) k = π k := by
    intro k hk; simp [Nat.ne_of_lt hk]
  refine ⟨⟨?_, ?_, ?_⟩, fun k => if k = g.size then y else π k, ?_, ?_, ?_⟩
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
    · exact ⟨Nat.lt_succ_of_lt (hg.2.1 e he).1, Nat.lt_succ_of_lt (hg.2.1 e he).2⟩
  · intro p hp
    exact ⟨Nat.lt_succ_of_lt (hg.2.2 p hp).1, Nat.lt_succ_of_lt (hg.2.2 p hp).2⟩
  · intro f hf
    simp only [CG.newNode, List.mem_cons, List.mem_append, List.mem_map] at hf
    rcases hf with (rfl | ⟨e, he, rfl⟩) | hf
    · simpa using hy
    · simpa using TB.gci_sound hT y e he
    · rw [keep _ (hg.1 f hf)]; exact hr.1 f hf
  · intro e he
    simp only [CG.newNode, List.mem_cons] at he
    rcases he with rfl | he
    · simp only [Nat.ne_of_lt hi, ite_false, ite_true]; exact hry
    · rw [keep _ (hg.2.1 e he).1, keep _ (hg.2.1 e he).2]; exact hr.2.1 e he
  · intro p hp
    simp only [CG.newNode] at hp
    rw [keep _ (hg.2.2 p hp).1, keep _ (hg.2.2 p hp).2]; exact hr.2.2 p hp

theorem geNodes_inv (hT : T.Sound I) {g : CG} {i n r c} (hi : i < g.size) (hg : g.WF)
    {π : Nat → I.Δ} (hr : g.Real I π) (hge : (Concept.atLeast n r c).sem I (π i)) :
    (g.geNodes T i n r c).Inv I := by
  obtain ⟨l, hnd, hlen, hs⟩ := hge
  let π' : Nat → I.Δ := fun k =>
    if h : g.size ≤ k ∧ k - g.size < l.length then l[k - g.size] else π k
  have keep : ∀ k, k < g.size → π' k = π k := by
    intro k hk; simp only [π']; rw [dite_eq_right_iff.2 (fun h => absurd h.1 (by omega))]
  have inK : ∀ k, k ∈ List.range' g.size n → ∃ h : k - g.size < l.length, π' k = l[k - g.size] := by
    intro k hk
    rw [List.mem_range'_1] at hk
    have h : g.size ≤ k ∧ k - g.size < l.length := ⟨hk.1, by omega⟩
    exact ⟨h.2, by simp [π', h]⟩
  have newL : ∀ k, k ∈ List.range' g.size n → π' k ∈ l := by
    intro k hk; obtain ⟨h, he⟩ := inK k hk; rw [he]; exact List.getElem_mem h
  have pw := List.pairwise_iff_getElem.1 (List.nodup_iff_pairwise_ne.1 hnd)
  refine ⟨⟨?_, ?_, ?_⟩, π', ?_, ?_, ?_⟩
  · intro f hf
    simp only [CG.geNodes, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map] at hf
    rcases hf with ⟨k, hk, rfl | ⟨e, _, rfl⟩⟩ | hf
    · have := List.mem_range'_1.1 hk; show k < g.size + n; omega
    · have := List.mem_range'_1.1 hk; show k < g.size + n; omega
    · have := hg.1 f hf; show f.1 < g.size + n; omega
  · intro e he
    simp only [CG.geNodes, List.mem_append, List.mem_map] at he
    rcases he with ⟨k, hk, rfl⟩ | he
    · have := List.mem_range'_1.1 hk; show i < g.size + n ∧ k < g.size + n; omega
    · have := hg.2.1 e he; show e.1 < g.size + n ∧ e.2.2 < g.size + n; omega
  · intro p hp
    simp only [CG.geNodes, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨k, hk, k', ⟨hk', _⟩, rfl⟩ | hp
    · have := List.mem_range'_1.1 hk; have := List.mem_range'_1.1 hk'
      show k < g.size + n ∧ k' < g.size + n; omega
    · have := hg.2.2 p hp; show p.1 < g.size + n ∧ p.2 < g.size + n; omega
  · intro f hf
    simp only [CG.geNodes, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map] at hf
    rcases hf with ⟨k, hk, rfl | ⟨e, he, rfl⟩⟩ | hf
    · exact (hs _ (newL k hk)).2
    · exact TB.gci_sound hT _ e he
    · rw [keep _ (hg.1 f hf)]; exact hr.1 f hf
  · intro e he
    simp only [CG.geNodes, List.mem_append, List.mem_map] at he
    rcases he with ⟨k, hk, rfl⟩ | he
    · show I.role r (π' i) (π' k)
      rw [keep i hi]; exact (hs _ (newL k hk)).1
    · rw [keep _ (hg.2.1 e he).1, keep _ (hg.2.1 e he).2]; exact hr.2.1 e he
  · intro p hp
    simp only [CG.geNodes, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hp
    rcases hp with ⟨k, hk, k', ⟨hk', hlt⟩, rfl⟩ | hp
    · show π' k ≠ π' k'
      obtain ⟨h1, e1⟩ := inK k hk
      obtain ⟨h2, e2⟩ := inK k' hk'
      have := List.mem_range'_1.1 hk
      rw [e1, e2]
      exact pw _ _ h1 h2 (by omega)
    · rw [keep _ (hg.2.2 p hp).1, keep _ (hg.2.2 p hp).2]; exact hr.2.2 p hp

theorem merge_inv {g : CG} {a b} (ha : a < g.size) (_hb : b < g.size) (hg : g.WF) {π : Nat → I.Δ}
    (hr : g.Real I π) (heq : π a = π b) : (g.mergeInto a b).Inv I := by
  have hren : ∀ k, π (CG.ren b a k) = π k := by
    intro k; simp only [CG.ren]; split
    · rename_i h; rw [h, heq]
    · rfl
  have bren : ∀ k, k < g.size → CG.ren b a k < g.size := by
    intro k hk; simp only [CG.ren]; split
    · exact ha
    · exact hk
  refine ⟨⟨?_, ?_, ?_⟩, π, ?_, ?_, ?_⟩
  · intro f hf
    simp only [CG.mergeInto, List.mem_append, List.mem_map, List.mem_filter] at hf
    rcases hf with ⟨_, _, rfl⟩ | hf
    · exact ha
    · exact hg.1 f hf
  · intro e he
    simp only [CG.mergeInto, List.mem_append, List.mem_map, List.mem_filter] at he
    rcases he with ⟨e', ⟨he', _⟩, rfl⟩ | he
    · exact ⟨bren _ (hg.2.1 e' he').1, bren _ (hg.2.1 e' he').2⟩
    · exact hg.2.1 e he
  · intro p hp
    simp only [CG.mergeInto, List.mem_append, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨p', ⟨hp', _⟩, rfl⟩ | hp
    · exact ⟨bren _ (hg.2.2 p' hp').1, bren _ (hg.2.2 p' hp').2⟩
    · exact hg.2.2 p hp
  · intro f hf
    simp only [CG.mergeInto, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at hf
    rcases hf with ⟨f', ⟨hf', hb'⟩, rfl⟩ | hf
    · have := hr.1 f' hf'; rw [hb', ← heq] at this; exact this
    · exact hr.1 f hf
  · intro e he
    simp only [CG.mergeInto, List.mem_append, List.mem_map, List.mem_filter] at he
    rcases he with ⟨e', ⟨he', _⟩, rfl⟩ | he
    · show I.role e'.2.1 (π (CG.ren b a e'.1)) (π (CG.ren b a e'.2.2))
      rw [hren, hren]; exact hr.2.1 e' he'
    · exact hr.2.1 e he
  · intro p hp
    simp only [CG.mergeInto, List.mem_append, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨p', ⟨hp', _⟩, rfl⟩ | hp
    · show π (CG.ren b a p'.1) ≠ π (CG.ren b a p'.2)
      rw [hren, hren]; exact hr.2.2 p' hp'
    · exact hr.2.2 p hp

theorem exec_sound (hI : K.Models I) (hT : T.Sound I) {g : CG} (a : Act) (hg : g.Inv I) :
    (exec K T g a).Good I := by
  obtain ⟨hw, π, hr⟩ := hg
  have hw' := hw
  have hf := fun {k e} (h : g.has k e = true) => hr.1 _ (CG.has_mem h)
  cases a with
  | add i c w =>
    simp only [exec]; split
    · rename_i h; exact add_inv h.1 hw hr (why_sound hI hT hr w h.2)
    · trivial
  | br i c d =>
    simp only [exec]; split
    · rename_i h
      rcases hf h.2 with hc | hd
      · exact .inl (add_inv h.1 hw hr hc)
      · exact .inr (add_inv h.1 hw hr hd)
    · trivial
  | brR i c d =>
    simp only [exec]; split
    · rename_i h
      rcases hf h.2 with hd | hc
      · exact .inr (add_inv h.1 hw hr hd)
      · exact .inl (add_inv h.1 hw hr hc)
    · trivial
  | new i r c =>
    simp only [exec]; split
    · rename_i h; exact newNode_inv hT h.1 hw hr (hf h.2)
    · trivial
  | ge i n r c =>
    simp only [exec]; split
    · rename_i h; exact geNodes_inv hT h.1 hw hr (hf h.2)
    · trivial
  | choose i c =>
    simp only [exec]; split
    · rename_i h
      by_cases hc : c.sem I (π i)
      · exact .inl (add_inv h hw hr hc)
      · exact .inr (add_inv h hw hr ((nnf_sem I _ _).2 hc))
    · trivial
  | merge a b =>
    simp only [exec]; split
    · rename_i h
      by_cases he : π a = π b
      · exact .inl (merge_inv h.1 h.2 hw hr he)
      · exact .inr (addNeq_inv h.1 h.2 hw hr he)
    · trivial
  | nomMerge a b o =>
    simp only [exec]; split
    · rename_i h
      obtain ⟨ha, hb, h1, h2⟩ := h
      obtain ⟨x, _, hu⟩ := hI.2.2.2.1 o
      exact merge_inv ha hb hw hr ((hu _ (hf h1)).trans (hu _ (hf h2)).symm)
    · trivial
  | chain x rs t ys =>
    simp only [exec]; split
    · rename_i h
      obtain ⟨hx, hy, hp, ht⟩ := h
      have hp := path_sound hI hr rs x ys hp
      refine addEdge_inv hx hy hw hr ?_
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at ht
      rcases ht with ht | ⟨rfl, ht⟩
      · exact hI.2.2.1.2.2.2.1 _ ht _ _ hp
      · obtain ⟨y, h1, z, h2, h3⟩ := hp
        cases h3
        exact transAll_sound hI.2.2.1 ht _ _ _ h1 h2
    · trivial
  | selfEdge i r =>
    simp only [exec]; split
    · rename_i h; exact addEdge_inv h.1 h.1 hw hr (hf h.2)
    · trivial
  | clashSelf i r =>
    simp only [exec]; split
    · rename_i h; exact hf h.1 (nbr_sound hI hr h.2)
    · trivial
  | clashDisj i j r s =>
    simp only [exec]; split
    · rename_i h
      exact hI.2.2.1.2.2.2.2 _ (List.contains_iff_mem.1 h.1) _ _
        (nbr_sound hI hr h.2.1) (nbr_sound hI hr h.2.2)
    · trivial
  | clashData i ls =>
    simp only [exec]; split
    · rename_i h
      obtain ⟨hall, hpos, href⟩ := h
      simp only [List.all_eq_true] at hall
      obtain ⟨⟨b, a⟩, hl, hb⟩ := List.any_eq_true.1 hpos
      simp only at hb; subst hb
      obtain ⟨v, hv, _⟩ := (by simpa [DLit.concept] using hf (hall _ hl) :
        (Concept.data a).sem I (π i))
      have := refute_sound href v
      rw [← Bool.not_eq_true] at this
      apply this
      apply List.all_eq_true.2
      rintro ⟨b, a'⟩ hl'
      have hs := hf (hall _ hl')
      cases b
      · simp only [DLit.concept, Bool.false_eq_true, ite_false, sem] at hs
        cases hm : a'.mem v with
        | false => rfl
        | true => exact absurd ⟨v, hv, hm⟩ hs
      · simp only [DLit.concept, ite_true, sem] at hs
        obtain ⟨w, hw, hm⟩ := hs
        rw [hv] at hw; cases hw
        simp [hm]
    · trivial
  | valMerge a b v =>
    simp only [exec]; split
    · rename_i h
      obtain ⟨ha, hb, h1, h2⟩ := h
      obtain ⟨u, hu, eu⟩ := hf h1
      obtain ⟨w, hw, ew⟩ := hf h2
      simp only [DAtom.mem, beq_iff_eq] at eu ew
      subst eu; subst ew
      exact merge_inv ha hb hw' hr (hI.2.2.2.2 _ _ _ hu hw)
    · trivial
  | clashBot i =>
    simp only [exec]; split
    · rename_i h; exact hf h
    · trivial
  | clash i c =>
    simp only [exec]; split
    · rename_i h; exact hf h.2 (hf h.1)
    · trivial
  | clashNeq i =>
    simp only [exec]; split
    · rename_i h; exact hr.2.2 _ (by simpa using h) rfl
    · trivial
  | clashLe i n r c ys =>
    simp only [exec]; split
    · rename_i h
      obtain ⟨hle, hn, hall, hpn⟩ := h
      simp only [List.all_eq_true, Bool.and_eq_true] at hall
      have := hf hle (ys.map π) (pairNeq_nodup hr ys hpn) (by
        intro v hv
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
        exact ⟨nbr_sound hI hr (hall y hy).2, hf (hall y hy).1⟩)
      rw [List.length_map] at this
      omega
    · trivial
  | done => trivial

end Sound

/-! ## Search -/

inductive GRes where
  | unsat
  | sat (g : CG)
  | unknown
  deriving Inhabited

/-- `find` proposes the next step; on a split, the right branch is tried only if the left one is
unsatisfiable -/
def run (K : KB) (T : TB) (find : CG → Act) : Nat → CG → GRes
  | 0, _ => .unknown
  | n+1, g => match exec K T g (find g) with
    | .clash => .unsat
    | .one g' => run K T find n g'
    | .two g1 g2 => match run K T find n g1 with
      | .unsat => run K T find n g2
      | r => r
    | .done => .sat g
    | .bad => .unknown

/-- If the search says "unsatisfiable", the graph is not realizable; this holds for every `find` -/
theorem run_sound {K : KB} {T : TB} {I : Interp} (hI : K.Models I) (hT : T.Sound I)
    (find : CG → Act) : ∀ n g, run K T find n g = .unsat → ¬ g.Inv I := by
  intro n
  induction n with
  | zero => intro g h; simp [run] at h
  | succ n ih =>
    intro g h hg
    have hgood := exec_sound hI hT (find g) hg
    simp only [run] at h
    revert h hgood
    cases exec K T g (find g) with
    | clash => intro _ h; exact h
    | one g' => intro h hgood; exact ih g' h hgood
    | two g1 g2 =>
      intro h hgood
      dsimp only at h
      cases h1 : run K T find n g1 with
      | unsat =>
        rw [h1] at h
        rcases hgood with hg1 | hg2
        · exact ih g1 h1 hg1
        · exact ih g2 h hg2
      | sat _ => rw [h1] at h; simp at h
      | unknown => rw [h1] at h; simp at h
    | done => intro h; simp at h
    | bad => intro h; simp at h

/-! ## Replayable refutations (dependency metadata is never trusted) -/

/-- A refutation contains only existing checked actions. -/
inductive Refutation where
  | close (a : Act)
  | step (a : Act) (oldSize : Nat) (next : Refutation)
  | split (a : Act) (left right : Refutation)

/-- Replay a refutation against a graph. No search metadata is consulted. -/
def Refutation.check (K : KB) (T : TB) (g : CG) : Refutation → Bool
  | .close a => match exec K T g a with | .clash => true | _ => false
  | .step a _ p => match exec K T g a with | .one g' => p.check K T g' | _ => false
  | .split a p q => match exec K T g a with
    | .two g1 g2 => p.check K T g1 && q.check K T g2
    | _ => false

theorem Refutation.check_sound {K : KB} {T : TB} {I : Interp}
    (hI : K.Models I) (hT : T.Sound I) (p : Refutation) :
    ∀ g, p.check K T g = true → ¬ g.Inv I := by
  induction p with
  | close a =>
    intro g hp hg
    have he := exec_sound hI hT a hg
    cases h : exec K T g a <;> simp_all [Refutation.check, Out.Good]
  | step a oldSize p ih =>
    intro g hp hg
    have he := exec_sound hI hT a hg
    cases h : exec K T g a <;> simp_all [Refutation.check, Out.Good]
  | split a p q ihp ihq =>
    intro g hp hg
    have he := exec_sound hI hT a hg
    cases h : exec K T g a <;> simp_all [Refutation.check, Out.Good]

/-- Node renaming used only while rebuilding a candidate certificate. -/
def Why.rename (f : Nat → Nat) : Why → Why
  | .dom y r => .dom (f y) r
  | .allF j r s => .allF (f j) r s
  | .allB j r s => .allB (f j) r s
  | .transF j r t s d => .transF (f j) r t s d
  | .transB j r t s d => .transB (f j) r t s d
  | w => w

def Act.rename (f : Nat → Nat) : Act → Act
  | .add i c w => .add (f i) c (w.rename f)
  | .br i c d => .br (f i) c d
  | .brR i c d => .brR (f i) c d
  | .new i r c => .new (f i) r c
  | .ge i n r c => .ge (f i) n r c
  | .choose i c => .choose (f i) c
  | .merge a b => .merge (f a) (f b)
  | .nomMerge a b o => .nomMerge (f a) (f b) o
  | .chain x rs t ys => .chain (f x) rs t (ys.map f)
  | .selfEdge i r => .selfEdge (f i) r
  | .clashSelf i r => .clashSelf (f i) r
  | .clashDisj i j r s => .clashDisj (f i) (f j) r s
  | .clashData i ls => .clashData (f i) ls
  | .valMerge a b v => .valMerge (f a) (f b) v
  | .clashBot i => .clashBot (f i)
  | .clash i c => .clash (f i) c
  | .clashNeq i => .clashNeq (f i)
  | .clashLe i n r c ys => .clashLe (f i) n r c (ys.map f)
  | .done => .done

/-- Rebuild after dropping a branch. Allocation hints allow surviving new nodes to be
renumbered when earlier allocations disappear. Hints and renaming are untrusted; the
returned tree is checked in full before an unsatisfiable answer is accepted. -/
def Refutation.rebuildWith (K : KB) (T : TB) (g : CG) (rename : Nat → Nat) :
    Refutation → Option Refutation
  | .close a =>
    let a' := a.rename rename
    match exec K T g a' with
    | .clash => some (.close a')
    | _ => none
  | .step a oldSize p =>
    let a' := a.rename rename
    match exec K T g a' with
    | .one g' =>
      let allocated := g'.size - g.size
      let rename' := if allocated == 0 then rename else fun k =>
        if oldSize ≤ k && k < oldSize + allocated then g.size + (k - oldSize) else rename k
      (p.rebuildWith K T g' rename').map (.step a' g.size)
    | _ => p.rebuildWith K T g rename
  | .split a p q =>
    let a' := a.rename rename
    match exec K T g a' with
    | .two g1 g2 => do
      let p' ← p.rebuildWith K T g1 rename
      let q' ← q.rebuildWith K T g2 rename
      pure (.split a' p' q')
    | _ => (p.rebuildWith K T g rename).orElse fun _ => q.rebuildWith K T g rename

def Refutation.rebuild (K : KB) (T : TB) (g : CG) (p : Refutation) : Option Refutation :=
  p.rebuildWith K T g id

/-- Search-only dependency labels for facts, edges, node existence, and inequalities. -/
abbrev Dependencies := List Nat
inductive LabelKey where
  | fact (i : Nat) (c : Concept)
  | edge (i : Nat) (r : Role) (j : Nat)
  | node (i : Nat)
  | neq (i j : Nat)
  deriving BEq

abbrev Labels := List (LabelKey × Dependencies)

def getLabel (ls : Labels) (key : LabelKey) : Dependencies :=
  ((ls.find? fun p => p.1 == key).map Prod.snd).getD []

def labelOf (ls : Labels) (i : Nat) (c : Concept) := getLabel ls (.fact i c)
def edgeLabel (ls : Labels) (i : Nat) (r : Role) (j : Nat) := getLabel ls (.edge i r j)
def neqLabel (ls : Labels) (i j : Nat) :=
  (getLabel ls (.neq i j) ++ getLabel ls (.neq j i)).eraseDups

def neighborDeps (K : KB) (g : CG) (ls : Labels) (i : Nat) (r : Role) (j : Nat) : Dependencies :=
  match g.edges.find? (fun e =>
    (e.1 == i && e.2.2 == j && (upF K.rbox e.2.1).contains r) ||
    (e.1 == j && e.2.2 == i && (upB K.rbox e.2.1).contains r)) with
  | some e => edgeLabel ls e.1 e.2.1 e.2.2
  | none => []

def actionDeps (K : KB) (g : CG) (ls : Labels) : Act → Dependencies
  | .add i c (.andL d) => labelOf ls i (c ⊓ d)
  | .add i c (.andR d) => labelOf ls i (d ⊓ c)
  | .add i _ (.lazy a) => labelOf ls i a
  | .add i _ (.dom j r) => neighborDeps K g ls i r j
  | .add i c (.allF j r s) => (labelOf ls j (.all s c) ++ edgeLabel ls j r i).eraseDups
  | .add i c (.allB j r s) => (labelOf ls j (.all s c) ++ edgeLabel ls i r j).eraseDups
  | .add i _ (.transF j r _ s d) => (labelOf ls j (.all s d) ++ edgeLabel ls j r i).eraseDups
  | .add i _ (.transB j r _ s d) => (labelOf ls j (.all s d) ++ edgeLabel ls i r j).eraseDups
  | .new i r c => labelOf ls i (.ex r c)
  | .ge i n r c => labelOf ls i (.atLeast n r c)
  | .br i c d | .brR i c d => labelOf ls i (c ⊔ d)
  | .choose i _ => getLabel ls (.node i)
  | .merge a b => (getLabel ls (.node a) ++ getLabel ls (.node b)).eraseDups
  | .nomMerge a b o => (labelOf ls a (.nom o) ++ labelOf ls b (.nom o)).eraseDups
  | .chain x rs _ ys => ((x :: ys).zip (rs.zip ys)).flatMap (fun (i, r, j) =>
      neighborDeps K g ls i r j) |>.eraseDups
  | .selfEdge i r => labelOf ls i (.self r)
  | .clashSelf i r => (labelOf ls i (∼(.self r)) ++ neighborDeps K g ls i r i).eraseDups
  | .clashDisj i j r s => (neighborDeps K g ls i r j ++ neighborDeps K g ls i s j).eraseDups
  | .clashData i ds => (ds.flatMap fun l => labelOf ls i (DLit.concept l)).eraseDups
  | .valMerge a b v => (labelOf ls a (.data (.value v)) ++ labelOf ls b (.data (.value v))).eraseDups
  | .clashBot i => labelOf ls i .bot
  | .clash i c => (labelOf ls i c ++ labelOf ls i (∼c)).eraseDups
  | .clashNeq i => neqLabel ls i i
  | .clashLe i n r c ys =>
    (labelOf ls i (.atMost n r c) ++ ys.flatMap (fun y =>
      labelOf ls y c ++ neighborDeps K g ls i r y) ++
      ys.flatMap (fun y => ys.filter (· != y) |>.flatMap (neqLabel ls y))).eraseDups
  | .done => []

/-- Copy premise labels through a merge, including equality dependencies. All other
new facts, edges, inequalities and nodes inherit the dependencies of their generating rule.
Copying a duplicate must not overwrite an existing shorter dependency set. -/
def extendLabels (ls : Labels) (g g' : CG) (ds : Dependencies) (act : Act) : Labels :=
  let merged := match act with
    | .merge a b => if g'.dead.length > g.dead.length then some (a, b) else none
    | .nomMerge a b _ | .valMerge a b _ => some (a, b)
    | _ => none
  let factDeps := fun f => match merged with
    | some (_, b) =>
      let copied := (labelOf ls b f.2 ++ ds).eraseDups
      let old := labelOf ls f.1 f.2
      if g.has f.1 f.2 && old.length ≤ copied.length then old else copied
    | none => ds
  let edgeDeps := fun e => match merged with
    | some (a, b) =>
      let copied := ((g.edges.filter (fun old =>
        (CG.ren b a old.1, old.2.1, CG.ren b a old.2.2) == e)).flatMap
          (fun old => edgeLabel ls old.1 old.2.1 old.2.2) ++ ds).eraseDups
      let old := edgeLabel ls e.1 e.2.1 e.2.2
      if g.hasE e.1 e.2.1 e.2.2 && old.length ≤ copied.length then old else copied
    | none => ds
  let pairDeps := fun p => match merged with
    | some (a, b) =>
      let copied := ((g.neq.filter (fun old => (CG.ren b a old.1, CG.ren b a old.2) == p)).flatMap
        (fun old => neqLabel ls old.1 old.2) ++ ds).eraseDups
      let old := getLabel ls (.neq p.1 p.2)
      if g.neq.contains p && old.length ≤ copied.length then old else copied
    | none => ds
  (g'.facts.take (g'.facts.length - g.facts.length)).map (fun f => (.fact f.1 f.2, factDeps f)) ++
  (g'.edges.take (g'.edges.length - g.edges.length)).map (fun e => (.edge e.1 e.2.1 e.2.2, edgeDeps e)) ++
  (g'.neq.take (g'.neq.length - g.neq.length)).map (fun p => (.neq p.1 p.2, pairDeps p)) ++
  (List.range' g.size (g'.size - g.size)).map (fun i => (.node i, ds)) ++ ls

inductive JumpResult where
  | unsat (proof : Refutation) (deps : Dependencies)
  | sat (g : CG)
  | unknown

/-- Optional experiments; default settings are chosen from regression measurements. -/
structure SearchOptions where
  semantic : Bool := false
  cache : Bool := false
  /-- On a jump, keep the proof as it is (v0.22). It then holds only below the skipped branches, and
  the caller must rebuild it at the root. Rebuilding at every skipped branch is quadratic -/
  late : Bool := false

/-- The disjunctions (node, C ⊔ D) split in a refutation, at most `k` of them, from a walk over at
most `n` steps (v0.23). After jumps these are the ones that matter for the conflict -/
def Refutation.splits : Nat → Nat → List Refutation → List (Nat × Concept) → List (Nat × Concept)
  | 0, _, _, acc => acc
  | _, _, [], acc => acc
  | n+1, k, p :: ps, acc =>
    if acc.length ≥ k then acc else match p with
    | .close _ => splits n k ps acc
    | .step _ _ p => splits n k (p :: ps) acc
    | .split a p q => splits n k (p :: q :: ps) <| match a with
      | .br i c d | .brR i c d => (i, .or c d) :: acc
      | _ => acc

/-- Dependency-directed search. A jump is only a proposal: rebuilding must succeed, and
`runJump` independently checks the complete resulting tree before reporting unsatisfiability.
Branch identifiers decrease with fuel, so no ancestor shares an identifier with a descendant.
Semantic branching uses a checked choose/split tree. The optional cache replays only a closed
left-branch refutation on the right; open graphs and unknowns are never cached. -/
def searchJumpWith {σ : Type} (options : SearchOptions) (K : KB) (T : TB) (find : σ → CG → Act × σ)
    (note : σ → CG → Refutation → σ := fun s _ _ => s) :
    Nat → σ → CG → Labels → Dependencies → JumpResult
  | 0, _, _, _, _ => .unknown
  | n+1, st, g, ls, active =>
    let (a, st) := find st g
    let ds := actionDeps K g ls a
    match exec K T g a with
    | .clash => .unsat (.close a) ds
    | .one g' => match searchJumpWith options K T find note n st g' (extendLabels ls g g' ds a) active with
      | .unsat p deps => .unsat (.step a g.size p) deps
      | r => r
    | .two g1 g2 =>
      let branch := n+1
      let next := branch :: active
      let labels := (branch :: ds).eraseDups
      match searchJumpWith options K T find note n st g1 (extendLabels ls g g1 labels a) next with
      | .unsat p dp =>
        let jump := if dp.contains branch then none else if options.late then some p else p.rebuild K T g
        match jump with
        | some p' => .unsat p' dp
        | none =>
          let right := match a with
            | .br i c _ => if options.semantic then g2.add i (nnf (∼c)) else g2
            | _ => g2
          let cached := if options.cache then p.rebuild K T right else none
          let result := match cached with
            | some q => JumpResult.unsat q next
            | none => searchJumpWith options K T find note n (note st g p) right (extendLabels ls g right labels a) next
          match result with
          | .unsat q dq =>
            let jump := if dq.contains branch then none else if options.late then some q else q.rebuild K T g
            match jump with
            | some q' => .unsat q' dq
            | none =>
              let proof := match a with
                | .br i c _ => if options.semantic then
                    .split (.choose i c) p (.split a p q) else .split a p q
                | _ => .split a p q
              .unsat proof ((dp ++ dq).eraseDups.filter (· != branch))
          | r => r
      | r => r
    | .done => .sat g
    | .bad => .unknown

def searchJump (K : KB) (T : TB) (find : CG → Act) (n : Nat) (g : CG) :=
  searchJumpWith {} K T (fun (_ : Unit) g => (find g, ())) (fun s _ _ => s) n () g

/-- Verified boundary around the untrusted dependency-directed search. -/
def runJump {σ : Type} (K : KB) (T : TB) (find : σ → CG → Act × σ) (st : σ) (fuel : Nat) (g : CG)
    (late : Bool := false) (note : σ → CG → Refutation → σ := fun s _ _ => s) : GRes :=
  let eager := fun (_ : Unit) => match searchJumpWith {} K T find (fun s _ _ => s) fuel st g [] [] with
    | .unsat p _ => if p.check K T g then .unsat else .unknown
    | .sat g' => .sat g'
    | .unknown => .unknown
  if late then match searchJumpWith { late } K T find note fuel st g [] [] with
    | .unsat p _ => match p.rebuild K T g with
      -- If the proof cannot be rebuilt, a jump went too far
      | some p => if p.check K T g then .unsat else eager ()
      | none => eager ()
    | .sat g' => .sat g'
    | .unknown => .unknown
  else eager ()

theorem runJump_sound {σ : Type} {K : KB} {T : TB} {I : Interp} (hI : K.Models I) (hT : T.Sound I)
    (find : σ → CG → Act × σ) (st : σ) (n : Nat) (g : CG) (late : Bool)
    (note : σ → CG → Refutation → σ) :
    runJump K T find st n g late note = .unsat → ¬ g.Inv I := by
  have eager : (match searchJumpWith {} K T find (fun s _ _ => s) n st g [] [] with
      | .unsat p _ => if p.check K T g then GRes.unsat else .unknown
      | .sat g' => .sat g'
      | .unknown => .unknown) = .unsat → ¬ g.Inv I := by
    split
    · split
      · intro _; exact Refutation.check_sound hI hT _ g ‹_›
      · simp
    · simp
    · simp
  unfold runJump
  dsimp only
  split
  · split
    · split
      · split
        · intro _; exact Refutation.check_sound hI hT _ g ‹_›
        · exact eager
      · exact eager
    · simp
    · simp
  · exact eager

/-! ## Rule finder (no proof needed) -/

inductive BSt where
  | live
  /-- Blocked by ancestor w -/
  | blocked (w : Nat)
  /-- Merged away, or an ancestor is blocked: the whole subtree is discarded -/
  | gone
  deriving Inhabited, BEq

def Concept.isNom : Concept → Bool | .nom _ => true | _ => false

/-- Index rebuilt from the completion graph at every step -/
structure View where
  lab : Array (List Concept)
  par : Array (Option Nat)
  /-- Adjacency list: (true, r, y) is the edge i —r→ y, and (false, r, y) is the edge y —r→ i -/
  adj : Array (List (Bool × Role × Nat))
  st : Array BSt
  deriving Inhabited, BEq

def setEq {α} [BEq α] (a b : List α) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- The edges between x and y (with direction) -/
def View.sig (adj : Array (List (Bool × Role × Nat))) (x y : Nat) : List (Bool × Role) :=
  (adj[x]!.filter (·.2.2 == y)).map fun e => (e.1, e.2.1)

/-- Search upward from p for an ancestor that blocks j. If `pw` is true, use pairwise blocking
(when ≤ is present); otherwise use equality blocking -/
def findBlocker (links : Nat → List (Bool × Role × Role × Concept)) (roots : List Nat) (pw : Bool) (lab : Array (List Concept)) (par : Array (Option Nat))
    (adj : Array (List (Bool × Role × Nat))) (j p : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, w =>
    let ok := !roots.contains w && !(lab[w]!.any Concept.isNom) && setEq lab[w]! lab[j]! &&
      setEq (links w) (links j) &&
      (!pw || match par[w]! with
        | some x' => setEq lab[x']! lab[p]! && setEq (View.sig adj x' w) (View.sig adj p j)
        | none => false)
    if ok then some w
    else match par[w]! with
      | some q => findBlocker links roots pw lab par adj j p n q
      | none => none

/-- With role chains, an edge can join a node to a distant one, so a ∀ there also constrains what
lies below the node. Collect these: (direction, role, s, C) for each edge to a node u that is not
below j and has ∀s.C. Blocking compares them (v0.13); search code only. -/
def View.links (lab : Array (List Concept)) (par : Array (Option Nat))
    (adj : Array (List (Bool × Role × Nat))) (j : Nat) : List (Bool × Role × Role × Concept) :=
  let rec below : Nat → Nat → Bool
    | 0, _ => false
    | n+1, u => u == j || match par[u]! with
      | some p => below n p
      | none => false
  (adj[j]!.flatMap fun (d, r, u) => if below (par.size + 1) u then [] else
    lab[u]!.filterMap fun | .all s c => some (d, r, s, c) | _ => none).eraseDups

def CG.hasAtMost (g : CG) : Bool := g.facts.any fun f => match f.2 with | .atMost .. => true | _ => false

/-- Append the state of node j to the states of the nodes before it. Nodes are numbered in creation
order, so a parent always comes first -/
def CG.status (g : CG) (lab : Array (List Concept)) (par : Array (Option Nat))
    (adj : Array (List (Bool × Role × Nat))) (chains pw : Bool) (st : Array BSt) (j : Nat) : Array BSt :=
  let links := fun j => if chains then View.links lab par adj j else []
  st.push <| if g.dead.contains j then .gone else if g.roots.contains j then .live else match par[j]! with
    | none => .live
    | some p => match st[p]! with
      | .live => if lab[j]!.any Concept.isNom then .live else
        match findBlocker links g.roots pw lab par adj j p (j + 1) p with
        | some w => .blocked w
        | none => .live
      | _ => .gone

def CG.view (g : CG) (chains : Bool := false) : View :=
  let lab := g.facts.foldl (fun a f => a.modify f.1 (f.2 :: ·)) (Array.replicate g.size [])
  let par := g.tree.foldl (fun a e => a.set! e.2 (some e.1)) (Array.replicate g.size none)
  let adj := g.edges.foldl (fun a e => (a.modify e.1 ((true, e.2.1, e.2.2) :: ·)).modify e.2.2
    ((false, e.2.1, e.1) :: ·)) (Array.replicate g.size [])
  { lab, par, adj, st := (List.range g.size).foldl (CG.status g lab par adj chains g.hasAtMost) #[] }

/-- Greedily pick a set of pairwise-distinct nodes; start once from each node and keep the largest -/
def greedyNeq (g : CG) (ys : List Nat) : List Nat :=
  let one (l : List Nat) := l.foldl (fun s y => if s.all (g.isNeq y ·) then s ++ [y] else s) []
  ys.foldl (fun best y => let s := one (y :: ys.erase y); if best.length < s.length then s else best) []

/-- Nominal introduction for a named node with a qualifying blockable
predecessor. Implement the cardinality guess as checked binary cuts: choose
≤1 or ≥2, then ≤2 or ≥3, and so on. The positive lower bound is also checked.
An exact bound lets the ordinary ≥ rule generate pairwise distinct root
witnesses. Merge each unclassified neighbor into a compatible root, retaining
the disequality alternative. No fresh name is added to the interpretation. -/
def nnStep (g : CG) (v : View) (nbrs : Nat → Role → List Nat) (i : Nat) : Option Act :=
  let named := fun j => g.roots.contains j || v.lab[j]!.any Concept.isNom
  if v.st[i]! != .live || !named i then none else
  v.lab[i]!.findSome? fun
    | .atMost n r c =>
      if n == 0 || v.lab[i]!.any (fun
        | .atMost k s d => k < n && r == s && c == d
        | _ => false) then none else
      let ys := (nbrs i r).filter fun y => v.lab[y]!.contains c
      let roots := greedyNeq g (ys.filter named)
      if n ≤ roots.length then
        ys.findSome? fun y =>
          if named y then none else
          roots.findSome? fun z => if g.isNeq z y then none else some (.merge (min z y) (max z y))
      else if !ys.any (fun y => !named y && v.adj[i]!.any (fun (forward, _, j) =>
        !forward && j == y)) then none
      else if !v.lab[i]!.contains (.atLeast 1 r c) then some (.choose i (.atLeast 1 r c))
      else match (List.range' 1 (n - 1)).find? fun k =>
        !v.lab[i]!.contains (.atLeast (k + 1) r c) with
        | some k => some (.choose i (.atMost k r c))
        | none => some (.ge i n r c)
    | _ => none

/-- The roles occurring in a concept -/
def Concept.roles : Concept → List Role
  | .top | .bot | .atom _ | .nom _ | .data _ => []
  | .neg c => c.roles
  | .and c d | .or c d => c.roles ++ d.roles
  | .self r => [r]
  | .ex r c | .all r c | .atLeast _ r c | .atMost _ r c => r :: c.roles

/-- The data literals in a label; empty unless one of them is positive -/
def dataLits (l : List Concept) : List DLit :=
  let ds := l.filterMap fun | .data a => some (true, a) | .neg (.data a) => some (false, a) | _ => none
  if ds.any (·.1) then ds else []

/-- The data nodes recorded as distinct from i -/
def rivals (g : CG) (v : View) (i : Nat) : List Nat :=
  (g.neq.filterMap fun p => if p.1 == i then some p.2 else if p.2 == i then some p.1 else none).eraseDups
    |>.filter fun j => v.st[j]! != .gone && !(dataLits v.lab[j]!).isEmpty

/-- Rules for data nodes (v0.15). If a node has no more possible values than rivals, split on one of
them; otherwise a free value always remains when the model is built. Data nodes reached through
disjoint roles must differ. -/
def dataStep (K : KB) (g : CG) (v : View) (nbrs : Nat → Role → List Nat) (nodes : List Nat) : Option Act :=
  let live := nodes.filter fun i => v.st[i]! != .gone
  (live.findSome? fun i =>
    let ds := dataLits v.lab[i]!
    if ds.isEmpty || ds.any (fun | (true, .value _) => true | _ => false) then none else
    let n := (rivals g v i).length
    if n == 0 then none else
    let vs := candidates ds (n + 1)
    if n < vs.length then none else
    (vs.find? fun x => !ds.contains (false, .value x)).map fun x => .choose i (.data (.value x))) <|>
  (if K.rbox.disj.isEmpty then none else live.findSome? fun i => K.rbox.disj.findSome? fun (r, s) =>
    (nbrs i r).findSome? fun a => if (dataLits v.lab[a]!).isEmpty then none else
      ((nbrs i s).find? fun b => a != b && !(dataLits v.lab[b]!).isEmpty && !g.isNeq a b).map fun b =>
        .merge (min a b) (max a b))

/-- The concept asks for a successor in every propositional alternative -/
def Concept.generates : Concept → Bool
  | .ex .. | .atLeast .. | .self _ => true
  | .and a b => a.generates || b.generates
  | .or a b => a.generates && b.generates
  | _ => false

/-- c follows from the label L by propositional rules alone -/
def trueIn (L : List Concept) : Concept → Bool
  | .or a b => trueIn L a || trueIn L b || L.contains (.or a b)
  | .and a b => (trueIn L a && trueIn L b) || L.contains (.and a b)
  | c => L.contains c

/-- ¬c follows from the label L by propositional rules alone -/
def falseIn (ex : Concept → Bool) (L : List Concept) : Concept → Bool
  | .or a b => falseIn ex L a && falseIn ex L b
  | .and a b => falseIn ex L a || falseIn ex L b
  | .neg c => L.contains c
  | .bot => true
  | c => ex c || L.contains (nnf (∼c))

/-- Tables computed once per knowledge base for the rule finder (v0.7): role closures, the
transitive roles, and the absorbed TBox grouped by trigger. Only the rule finder uses them; `exec`
still checks every step from the knowledge base itself. -/
structure FCtx where
  rt : List (Role × List Role × List Role)
  tall : List Role
  /-- `rt` in buckets by the hash of the role (v0.21), or empty -/
  rtab : Array (List (Role × List Role × List Role)) := #[]
  lz : List (Concept × List Concept)
  /-- `lz` in buckets by `Concept.key` (v0.20). Empty for proofs in the kernel -/
  tab : Array (List (Concept × List Concept)) := #[]
  /-- The pairs (a, b) with an inclusion {a} ⊑ ¬{b}, in buckets by `pairKey` -/
  apart : Array (List (String × String)) := #[]
  /-- Try the side of a disjunction that needs no new successors first (v0.18) -/
  easy : Bool := true
  /-- Remember scans without a result (v0.19). Proofs that run the reasoner in the kernel turn this off:
  the kernel reduces the bookkeeping slowly. The actions are the same. -/
  memo : Bool := true

/-- Group the triggers by key first: one pass over the TBox instead of one per trigger -/
def FCtx.bucket (trig : List (Concept × Concept)) : Array (List (Concept × List Concept)) :=
  (TB.buckets (trig.length + 1) trig).map fun l =>
    (l.map (·.1)).eraseDups.map fun t => (t, (l.filter (·.1 == t)).map (·.2))

/-- The inclusions {a} ⊑ ¬{b} (v0.21). With n different individuals there are n² of them, and they
matter only at a node that carries both nominals, so the finder does not copy them into labels -/
def apart? : Concept × Concept → Option (String × String)
  | (.nom a, .neg (.nom b)) => some (a, b)
  | _ => none

def pairKey (a b : String) : UInt64 := mixHash a.hash b.hash

def FCtx.make (K : KB) (T : TB) (fast : Bool := false) : FCtx :=
  let R := K.rbox
  let roles := (R.incl.flatMap (fun p => [p.1, p.2]) ++ R.trans ++
    R.chains.flatMap (fun p => p.2 :: p.1) ++ R.disj.flatMap (fun p => [p.1, p.2]) ++
    R.inv.flatMap (fun p => [p.1, p.2]) ++ T.dom.map (·.1) ++
    T.trig.flatMap (fun p => p.2.roles) ++ T.gci.flatMap Concept.roles).eraseDups
  let rt := roles.map fun r => (r, upF R r, upB R r)
  let pairs := if fast then T.trig.filterMap apart? else []
  -- With few pairs, copying them is cheaper than looking them up
  let few := pairs.length < 500
  { rt := rt
    rtab := if !fast then #[] else
      rt.foldl (fun q e => q.modify (slot e.1.hash q.size) (e :: ·)) (Array.replicate (rt.length + 1) [])
    tall := transAll R
    tab := if fast then bucket (if few then T.trig else T.trig.filter (apart? · |>.isNone)) else #[]
    apart := if few then #[] else
      pairs.foldl (fun q p => q.modify (slot (pairKey p.1 p.2) q.size) (p :: ·)) (Array.replicate (pairs.length + 1) [])
    lz := if fast then [] else (T.trig.map (·.1)).eraseDups.map fun t => (t, T.lazy t) }

/-- What the trigger c adds -/
def FCtx.lazy (X : FCtx) (c : Concept) : List Concept :=
  ((if X.tab.size != 0 then X.tab[slot c.key X.tab.size]! else X.lz).lookup c).getD []

/-- Is there an inclusion {a} ⊑ ¬{b}? -/
def FCtx.isApart (X : FCtx) (a b : String) : Bool :=
  X.apart.size != 0 && X.apart[slot (pairKey a b) X.apart.size]!.contains (a, b)

/-- Two nominals in the label L that exclude each other -/
def FCtx.apartIn (X : FCtx) (L : List Concept) : Option (String × String) :=
  if X.apart.size == 0 then none else
  let ns := L.filterMap fun | .nom a => some a | _ => none
  match ns with
  | [] | [_] => none
  | _ => ns.findSome? fun a => (ns.find? (X.isApart a)).map (a, ·)

/-- The label L excludes the nominal c -/
def FCtx.excludes (X : FCtx) (L : List Concept) : Concept → Bool
  | .nom b => X.apart.size != 0 && L.any fun | .nom a => X.isApart a b || X.isApart b a | _ => false
  | _ => false

/-- The roles above r, in both directions -/
def FCtx.role (X : FCtx) (r : Role) : Option (List Role × List Role) :=
  if X.rtab.size == 0 then X.rt.lookup r else X.rtab[slot r.hash X.rtab.size]!.lookup r

/-- Add the roles that occur only in the tested concept -/
def FCtx.withRoles (X : FCtx) (R : RBox) (c : Concept) : FCtx :=
  let new := c.roles.eraseDups.filter fun r => (X.role r).isNone
  let new := new.map fun r => (r, upF R r, upB R r)
  { X with
    rt := new ++ X.rt
    rtab := if X.rtab.size == 0 then #[] else
      new.foldl (fun q e => q.modify (slot e.1.hash q.size) (e :: ·)) X.rtab }

/-- What the finder remembers between steps (v0.19). `clash`, `data`, `det` and `split` mark nodes
where that scan found nothing. An entry stays valid until the node, its edges or a neighbor
changes, so skipping marked nodes never changes the action found.

The view is updated instead of rebuilt (v0.22). Apart from merges, a step only puts facts and edges
in front of the lists of the graph, so the view needs only those. -/
structure FState where
  last : Act := .done
  size : Nat := 0
  view : View := default
  /-- How many facts and edges the view covers -/
  facts : Nat := 0
  edges : Nat := 0
  /-- Is there a ≤, a data literal, or a nominal at two nodes? -/
  pw : Bool := false
  hasData : Bool := false
  twice : Bool := false
  clash : Array Bool := #[]
  data : Array Bool := #[]
  det : Array Bool := #[]
  split : Array Bool := #[]
  unit : Array Bool := #[]
  link : Array Bool := #[]
  /-- Disjunctions of recent conflicts, newest first (v0.23) -/
  hot : List (Nat × Concept) := []
  deriving Inhabited

/-- The nodes touched by the last action; `none` if it may have changed the whole graph -/
def FState.touched (s : FState) (size : Nat) : Option (List Nat) :=
  let new := (List.range (size - s.size)).map (s.size + ·)
  match s.last with
  | .add i _ _ | .br i _ _ | .brR i _ _ | .choose i _ => some [i]
  | .selfEdge i _ | .new i _ _ | .ge i _ _ _ => some (i :: new)
  | .chain i _ _ ys => some [i, CG.pathEnd i ys]
  | _ => none

/-- Does a nominal occur at two nodes that are not gone? One pass over the facts -/
def CG.nomTwice (g : CG) (v : View) : Bool :=
  let ns := g.facts.filterMap fun
    | (i, .nom o) => if v.st[i]! != .gone then some (o, i) else none
    | _ => none
  if ns.isEmpty then false else
  let n := ns.length + 1
  (ns.foldl (fun (q : Array (List (String × Nat)) × Bool) (o, i) =>
    let k := slot o.hash n
    if q.2 then q else
    (q.1.modify k ((o, i) :: ·), q.1[k]!.any fun p => p.1 == o && p.2 != i)) (Array.replicate n [], false)).2

/-- Bring the view and the marks up to date with the graph -/
def FState.refresh (s : FState) (g : CG) (chains : Bool) : FState :=
  let nf := g.facts.length
  let ne := g.edges.length
  let isData := fun (f : Nat × Concept) => match f.2 with | .data _ => true | _ => false
  match s.touched g.size with
  | none =>
    let no := Array.replicate g.size false
    let v := g.view chains
    { hot := s.hot, size := g.size, view := v, facts := nf, edges := ne, pw := g.hasAtMost
      hasData := g.facts.any isData, twice := g.nomTwice v
      clash := no, data := no, det := no, split := no, unit := no, link := no }
  | some l =>
    let fs := g.facts.take (nf - s.facts)
    let es := g.edges.take (ne - s.edges)
    let more := g.size - s.size
    let old := s.view
    -- `view` puts the oldest entries first
    let lab := fs.foldr (fun f a => a.modify f.1 (· ++ [f.2])) (old.lab ++ Array.replicate more [])
    let adj := es.foldr (fun e a => (a.modify e.2.2 (· ++ [(false, e.2.1, e.1)])).modify e.1
      (· ++ [(true, e.2.1, e.2.2)])) (old.adj ++ Array.replicate more [])
    let par := (g.tree.take more).foldl (fun a e => a.set! e.2 (some e.1)) (old.par ++ Array.replicate more none)
    let pw := s.pw || fs.any fun f => match f.2 with | .atMost .. => true | _ => false
    -- Blocking of a node depends on the node, its ancestors and the edges between them. With role
    -- chains, or when pairwise blocking starts, it can change anywhere
    let all := chains || pw != s.pw
    let below := (List.range g.size).foldl (fun (a : Array Bool) j =>
      a.push (l.contains j || match par[j]! with | some p => a[p]! | none => false)) #[]
    let st := (List.range g.size).foldl (fun st j =>
      if all || j ≥ s.size || below[j]! then g.status lab par adj chains pw st j else st.push old.st[j]!) #[]
    let v : View := { lab, par, adj, st }
    -- A node can also appear or disappear for the rules because blocking changed
    let moved := (List.range g.size).filter fun i => (old.st[i]?.getD .gone == .gone) != (st[i]! == .gone)
    let dirty := l ++ moved
    let grow := fun (q : Array Bool) => q ++ Array.replicate (g.size - q.size) false
    let reset := fun (q : Array Bool) (l : List Nat) => l.foldl (fun q i => q.setIfInBounds i false) q
    let near := dirty.flatMap fun i => i :: adj[i]!.map (·.2.2)
    { hot := s.hot, size := g.size, view := v, facts := nf, edges := ne, pw
      hasData := s.hasData || fs.any isData
      twice := if s.twice || !moved.isEmpty || fs.any (·.2.isNom) then g.nomTwice v else false
      clash := reset (grow s.clash) near, data := reset (grow s.data) dirty
      det := reset (grow s.det) near, split := reset (grow s.split) dirty
      unit := reset (grow s.unit) dirty
      link := reset (grow s.link) near }

/-- The first result of f on an unmarked live node; nodes without a result are marked -/
def scan (memo : Bool) (live : Nat → Bool) (nodes : List Nat) (q : Array Bool) (f : Nat → Option Act) : Option Act × Array Bool :=
  if !memo then (nodes.findSome? fun i => if live i then f i else none, q) else go nodes q
where
  go : List Nat → Array Bool → Option Act × Array Bool
    | [], q => (none, q)
    | i :: l, q =>
      if q[i]! || !live i then go l q else
      match f i with
      | some a => (some a, q)
      | none => go l (q.setIfInBounds i true)

/-- Remember the disjunctions of a conflict, to split them first from now on -/
def FState.note (s : FState) (g : CG) (p : Refutation) : FState :=
  let new := (Refutation.splits 4000 16 [p] []).filter (·.1 < g.size)
  if new.isEmpty then s else { s with hot := (new ++ s.hot).eraseDups.take 48 }

def findStep (K : KB) (T : TB) (X : FCtx) (s : FState) (g : CG) : Act × FState :=
  let chains := !K.rbox.chains.isEmpty
  let s := if X.memo then s.refresh g chains else s
  let v := if X.memo then s.view else g.view chains
  let done := fun (a : Act) (s : FState) => (a, { s with last := a })
  let R := K.rbox
  let upF (_ : RBox) (r : Role) : List Role := match X.role r with
    | some p => p.1
    | none => Dali.upF R r
  let upB (_ : RBox) (r : Role) : List Role := match X.role r with
    | some p => p.2
    | none => Dali.upB R r
  let nodes := List.range g.size
  let live (i : Nat) : Bool := v.st[i]! != .gone
  let isLive (i : Nat) : Bool := v.st[i]! == .live
  -- r-neighbors of i (those not discarded)
  let nbrs (i : Nat) (r : Role) : List Nat :=
    (v.adj[i]!.filterMap fun (d, r', y) =>
      if live y && (if d then upF R r' else upB R r').contains r then some y else none).eraseDups
  -- 1. Clashes
  if let some a := g.neq.findSome? fun p => if p.1 == p.2 then some (Act.clashNeq p.1) else none then done a s else
  let (clash, q) := scan X.memo live nodes (q := s.clash) fun i =>
    let L := v.lab[i]!
    if L.contains .bot then some (Act.clashBot i)
    else if let some (a, b) := X.apartIn L then
      if L.contains (.neg (.nom b)) then some (Act.clash i (.nom b))
      else some (Act.add i (.neg (.nom b)) (.lazy (.nom a)))
    else L.findSome? fun
      | .neg a => if L.contains a then some (Act.clash i a) else match a with
        | .self r => if (nbrs i r).contains i then some (Act.clashSelf i r) else none
        | _ => none
      | .atMost n r c =>
        let s := greedyNeq g ((nbrs i r).filter fun y => v.lab[y]!.contains c)
        if n < s.length then some (Act.clashLe i n r c s) else none
      | _ => none
  let s := { s with clash := q }
  if let some a := clash then done a s else
  let clash := if R.disj.isEmpty then none else nodes.findSome? fun i =>
    if !live i then none else R.disj.findSome? fun (r, s) =>
      let ys := nbrs i s
      ((nbrs i r).find? ys.contains).map fun j => Act.clashDisj i j r s
  let hasData := if X.memo then s.hasData else g.facts.any fun | (_, .data _) => true | _ => false
  if let some a := clash then done a s else
  let (clash, q) := if !hasData then (none, s.data) else scan X.memo live nodes (q := s.data) fun i =>
    let ds := dataLits v.lab[i]!
    if !ds.isEmpty && refute ds then some (Act.clashData i ds) else none
  let s := { s with data := q }
  if let some a := clash then done a s else
  -- 2. Merge nodes carrying the same nominal
  let twice := !X.memo || s.twice
  let noms := if !twice then none else nodes.findSome? fun i =>
    if !live i then none else
    v.lab[i]!.findSome? fun
      | .nom o => (nodes.filter fun j => i < j && live j).findSome? fun j =>
          if v.lab[j]!.contains (.nom o) then some (Act.nomMerge i j o) else none
      | _ => none
  let noms := noms <|> if !hasData then none else nodes.findSome? fun i =>
    if !live i then none else v.lab[i]!.findSome? fun
      | .data (.value x) => (nodes.find? fun j => i < j && live j && v.lab[j]!.contains (.data (.value x))).map
          fun j => Act.valMerge i j x
      | _ => none
  -- 3. Non-branching rules
  if let some a := noms then done a s else
  let (det, q) := scan X.memo live nodes (q := s.det) fun i =>
    let L := v.lab[i]!
    let loc := L.findSome? fun
      | .and a b =>
        if !L.contains a then some (Act.add i a (.andL b))
        else if !L.contains b then some (Act.add i b (.andR a)) else none
      | .self r => if (nbrs i r).contains i then
          (X.lazy (.self r)).findSome? fun e =>
            if L.contains e then none else some (Act.add i e (.lazy (.self r)))
        else some (Act.selfEdge i r)
      | c => (X.lazy c).findSome? fun e =>
          if L.contains e then none else some (Act.add i e (.lazy c))
    let alls := v.adj[i]!.findSome? fun (d, r, j) =>
      if !live j then none else v.lab[j]!.findSome? fun
        | .all s e =>
          if !d then
            -- Edge j —r→ i: propagate downward
            (if (upF R r).contains s && !L.contains e then some (Act.add i e (.allF j r s)) else none) <|>
            X.tall.findSome? fun t =>
              if (upF R r).contains t && (upF R t).contains s && !L.contains (.all t e)
              then some (Act.add i (.all t e) (.transF j r t s e)) else none
          else
            -- Edge i —r→ j: propagate upward
            (if (upB R r).contains s && !L.contains e then some (Act.add i e (.allB j r s)) else none) <|>
            X.tall.findSome? fun t =>
              if (upB R r).contains t && (upF R t).contains s && !L.contains (.all t e)
              then some (Act.add i (.all t e) (.transB j r t s e)) else none
        | _ => none
    -- Domain absorption (v0.6): i has an r-neighbor y
    let doms := if T.dom.isEmpty then none else v.adj[i]!.findSome? fun (d, r', y) =>
      if !live y then none else
      T.dom.findSome? fun (s, e) =>
        if (if d then upF R r' else upB R r').contains s && !L.contains e
        then some (Act.add i e (.dom y s)) else none
    loc <|> alls <|> doms
  let s := { s with det := q }
  if let some a := det then done a s else
  -- 3. Role chains (v0.13): add the implied edges. Transitive roles count as chains t ∘ t ⊑ t
  -- here, because their implied edges can be part of a longer path.
  let paths : List Role → Nat → List (List Nat) := fun rs => rs.foldr (fun r next i =>
    (nbrs i r).flatMap fun y => (next y).map (y :: ·)) (fun _ => [[]])
  let chs := if R.chains.isEmpty then none else
    (R.chains ++ X.tall.map fun t => ([t, t], t)).findSome? fun (rs, t) => nodes.findSome? fun i =>
      if !live i then none else (paths rs i).findSome? fun ys =>
        if (nbrs i t).contains (CG.pathEnd i ys) then none else some (Act.chain i rs t ys)
  if let some a := chs then done a s else
  -- Try the side without new successors first
  let split := fun i a b => if X.easy && a.generates && !b.generates then Act.brR i a b else Act.br i a b
  -- 4. ⊔: first the disjunctions with a false side (v0.18), which leave no real choice
  let (ors, q) := scan X.memo live nodes (q := s.unit) fun i =>
    let L := v.lab[i]!
    L.findSome? fun
      | .or a b => if (falseIn (X.excludes L) L a || falseIn (X.excludes L) L b) && !(trueIn L a || trueIn L b) then some (split i a b) else none
      | _ => none
  let s := { s with unit := q }
  if let some a := ors then done a s else
  -- Then the disjunctions of recent conflicts
  let ors := s.hot.findSome? fun (i, c) =>
    if !live i || s.split[i]! then none else
    let L := v.lab[i]!
    match c with
    | .or a b => if L.contains c && !(trueIn L a || trueIn L b) then some (split i a b) else none
    | _ => none
  if let some a := ors then done a s else
  -- ∃r.{o} leads to the node of o, which exists already (v0.23). It makes no choice and the graph
  -- does not grow, so it comes before the open disjunctions.
  -- Only after a conflict: many questions need none of these steps
  let (link, q) := if !X.memo || s.hot.isEmpty then (none, s.link) else scan true isLive nodes (q := s.link) fun i =>
    v.lab[i]!.findSome? fun
      | .ex r (.nom o) => if (nbrs i r).any (v.lab[·]!.contains (.nom o)) then none else some (Act.new i r (.nom o))
      | _ => none
  let s := { s with link := q }
  if let some a := link then done a s else
  let (ors, q) := scan X.memo live nodes (q := s.split) fun i =>
    let L := v.lab[i]!
    L.findSome? fun
      | .or a b => if trueIn L a || trueIn L b then none else some (split i a b)
      | _ => none
  let s := { s with split := q }
  if let some a := ors then done a s else
  -- 5. ≤: first choose, then merge
  let les := nodes.findSome? fun i =>
    if !live i then none else
    v.lab[i]!.findSome? fun
      | .atMost n r c =>
        let ns := nbrs i r
        (ns.findSome? fun y =>
          if v.lab[y]!.contains c || v.lab[y]!.contains (nnf (∼c)) || X.excludes v.lab[y]! c then none
          else some (Act.choose y c)) <|>
        (let ys := ns.filter fun y => v.lab[y]!.contains c
         if n < ys.length then
           ys.findSome? fun a => ys.findSome? fun b =>
             if a < b && !g.isNeq a b then some (Act.merge a b) else none
         else none)
      | _ => none
  -- 6. ∃ and ≥: only on unblocked nodes; do not create successors if suitable neighbors already exist
  let exs := nodes.findSome? fun i =>
    if !isLive i then none else
    v.lab[i]!.findSome? fun
      | .ex r c => if (nbrs i r).any (v.lab[·]!.contains c) then none else some (Act.new i r c)
      | .atLeast n r c =>
        if n ≤ (greedyNeq g ((nbrs i r).filter fun y => v.lab[y]!.contains c)).length then none
        else some (Act.ge i n r c)
      | _ => none
  done ((nodes.findSome? (nnStep g v nbrs) <|>
    (if hasData then dataStep K g v nbrs nodes else none) <|> les <|> exs).getD .done) s

/-- One step without memory -/
def findAct (K : KB) (T : TB) (X : FCtx) (g : CG) : Act := (findStep K T { X with memo := false } {} g).1

/-! ## Unraveling the finished graph into a model graph -/

/-- The graph nodes of nominals: the unblocked nodes with {o} in their labels -/
def CG.nomMap (g : CG) (v : View) (idx : Array (Option Nat)) : List (String × Nat) :=
  (List.range g.size).flatMap fun i =>
    if v.st[i]! != .live then [] else match idx[i]! with
      | some k => v.lab[i]!.filterMap fun | .nom o => some (o, k) | _ => none
      | none => []

/-- Choose a value for every data node, different from the values of its rivals and, if possible, from
all others (v0.15). Nodes with few possible values go first. -/
def CG.values (g : CG) (v : View) : List (Nat × Value) :=
  let ds := (List.range g.size).filterMap fun i =>
    let l := dataLits v.lab[i]!
    if v.st[i]! == .gone || l.isEmpty then none else some (i, l)
  if ds.isEmpty then [] else
  let ds := ds.map fun (i, l) => (i, candidates l (ds.length + 1))
  let ds := ds.mergeSort fun a b => a.2.length ≤ b.2.length
  ds.foldl (fun acc (i, vs) =>
    let rs := rivals g v i
    let taken := acc.filterMap fun (j, x) => if rs.contains j then some x else none
    match (vs.find? fun x => acc.all (·.2 != x)) <|> (vs.find? fun x => !taken.contains x) with
    | some x => (i, x) :: acc
    | none => acc) []

/-- Join the nodes that stand for the same data value -/
def Graph.joinVals (g : Graph) : Graph :=
  if g.vals.isEmpty then g else
  let rep (i : Nat) : Nat := match g.valOf i with
    | some v => ((g.vals.filter (·.2 == v)).map (·.1)).foldl min i
    | none => i
  let keep := (List.range g.n).filter fun i => rep i == i
  let idx := (Array.range g.n).map fun i => (keep.idxOf? (rep i)).getD 0
  { labels := (keep.map g.lab).toArray
    edges := (g.edges.map fun (i, r, j) => (idx[i]!, r, idx[j]!)).eraseDups
    noms := g.noms.map fun (a, i) => (a, idx[i]!)
    vals := (g.vals.filter fun p => rep p.1 == p.1).map fun (i, v) => (idx[i]!, v) }

def CG.toGraph (g : CG) (chains : Bool := false) : Graph :=
  let v := g.view chains
  let keep := (List.range g.size).filter fun i => v.st[i]! == .live
  let idx : Array (Option Nat) := keep.zipIdx.foldl (fun a (i, k) => a.set! i (some k))
    (Array.replicate g.size none)
  -- Replace each blocked node by the ancestor that blocks it
  let m (j : Nat) : Option Nat := match v.st[j]! with
    | .live => idx[j]!
    | .blocked w => idx[w]!
    | .gone => none
  let edges := g.edges.filterMap fun (p, r, j) =>
    match m p, m j with
    | some a, some b => some (a, r, b)
    | _, _ => none
  { labels := (keep.map fun i => posAtoms v.lab[i]!).toArray, edges := edges.eraseDups.reverse,
    noms := g.nomMap v idx
    vals := (g.values v).filterMap fun (i, x) => if v.st[i]! == .live then (idx[i]!).map (·, x) else none }

/-- An alternative unraveling: instead of folding a blocked node into its blocking ancestor w,
keep it as a separate node with its own label, and copy w's edges onto it (excluding the edge
between w and its parent). When several successors created by the ≥ rule are blocked by the same
ancestor, the first unraveling folds them into one and the count falls short; this one keeps the
count, but w's successors gain extra predecessors, so a ≤ over an inverse role may fail instead.
Both are checked with `Graph.check`, and whichever passes is used. -/
def CG.toGraphCopy (g : CG) (chains : Bool := false) : Graph :=
  let v := g.view chains
  let keep := (List.range g.size).filter fun i => v.st[i]! != .gone
  let idx : Array (Option Nat) := keep.zipIdx.foldl (fun a (i, k) => a.set! i (some k))
    (Array.replicate g.size none)
  let src (j : Nat) : Nat := match v.st[j]! with | .blocked w => w | _ => j
  let base := g.edges.filterMap fun (p, r, j) =>
    match v.st[p]!, idx[p]!, idx[j]! with
    | .live, some a, some b => some (a, r, b)
    | _, _, _ => none
  -- Blocked node y: copy the edges of its blocker w (except the one to w's parent)
  let copies := keep.flatMap fun y => match v.st[y]! with
    | .blocked w =>
      let pw := v.par[w]!
      g.edges.filterMap fun (p, r, j) =>
        if p == w && j == w then (idx[y]!).map fun a => (a, r, a)
        else if p == w && some j != pw then match idx[y]!, idx[src j]! with
          | some a, some b => some (a, r, b) | _, _ => none
        else if j == w && some p != pw && p != w then match idx[p]!, idx[y]! with
          | some a, some b => some (a, r, b) | _, _ => none
        else none
    | _ => []
  { labels := (keep.map fun i => posAtoms v.lab[i]!).toArray,
    edges := (base ++ copies).eraseDups.reverse, noms := g.nomMap v idx
    vals := (g.values v).filterMap fun (i, x) => (idx[i]!).map (·, x) }

def Concept.usesSelf : Concept → Bool
  | .self _ => true
  | .neg c | .ex _ c | .all _ c | .atLeast _ _ c | .atMost _ _ c => c.usesSelf
  | .and c d | .or c d => c.usesSelf || d.usesSelf
  | _ => false

/-- Which copy of its blocker each blocked node is folded into: the q-th node blocked by the same w
gets q+1. Also returns the number of copies needed. -/
def View.ranks (v : View) (n : Nat) : Array Nat × Nat :=
  let ws := (List.range n).foldl (fun (a : Array Nat × Array Nat) j => match v.st[j]! with
    | .blocked w => (a.1.set! j (a.2[w]! + 1), a.2.set! w (a.2[w]! + 1))
    | _ => a) (Array.replicate n 0, Array.replicate n 0)
  (ws.1, ws.1.foldl max 0 + 2)

/-- A third unraveling (v0.14): take several copies of the live part and lead each blocked node into
a *later* copy of its blocker, cyclically. Cycles then have at least three nodes, as asymmetric roles
require, and siblings blocked by the same node stay distinct. Nodes with a nominal exist once. -/
def CG.toGraphUnroll (g : CG) (chains : Bool := false) : Graph :=
  let v := g.view chains
  let (rank, m) := v.ranks g.size
  let live := (List.range g.size).filter fun i => v.st[i]! == .live
  if live.length * m > 300 then g.toGraph chains else
  let single (i : Nat) := g.roots.contains i || v.lab[i]!.any Concept.isNom
  let keep := (List.range m).flatMap fun c =>
    live.filterMap fun i => if single i && c != 0 then none else some (i, c)
  let at' (i c : Nat) : Option Nat := keep.idxOf? (i, if single i then 0 else c % m)
  let target (j c : Nat) : Option Nat := match v.st[j]! with
    | .live => at' j c
    | .blocked w => at' w (c + rank[j]!)
    | .gone => none
  let edges := (List.range m).flatMap fun c => g.edges.filterMap fun (p, r, j) =>
    match target p c, target j c with
    | some a, some b => some (a, r, b)
    | _, _ => none
  { labels := (keep.map fun (i, _) => posAtoms v.lab[i]!).toArray
    edges := edges.eraseDups.reverse
    noms := keep.zipIdx.flatMap fun ((i, _), k) =>
      v.lab[i]!.filterMap fun | .nom o => some (o, k) | _ => none
    vals := let vs := g.values v
      keep.zipIdx.filterMap fun ((i, _), k) => (vs.lookup i).map (k, ·) }

/-! ## Public interface -/

/-- The nominals occurring in the knowledge base and the concept (v0.5) -/
def KB.nomsWith (K : KB) (c : Concept) : List String :=
  (c.noms ++ K.defs.flatMap (·.2.noms) ++ K.gcis.flatMap (fun p => p.1.noms ++ p.2.noms)).eraseDups

/-- The initial graph: node 0 carries the concept being tested, and nodes 1…k are the nominals
that occur (v0.5) -/
def CG.init (K : KB) (T : TB) (c : Concept) : CG :=
  let ns := K.nomsWith c
  { facts := (0, nnf c) :: T.gci.map (0, ·) ++
      (List.range ns.length).flatMap fun i => (i + 1, .nom (ns.getD i "")) :: T.gci.map (i + 1, ·)
    edges := []
    size := ns.length + 1 }

theorem CG.init_inv {K : KB} {T : TB} {I : Interp} (hI : K.Models I) (hT : T.Sound I) {c : Concept}
    {x : I.Δ} (hc : c.sem I x) : (CG.init K T c).Inv I := by
  have hN := hI.2.2.2.1
  let ns := K.nomsWith c
  let π : Nat → I.Δ := fun k => if k = 0 then x else Classical.choose (hN (ns.getD (k - 1) ""))
  refine ⟨⟨?_, by simp [CG.init], by simp [CG.init]⟩, π, ?_, by simp [CG.init], by simp [CG.init]⟩
  · intro f hf
    simp only [CG.init, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_range] at hf
    rcases hf with (rfl | ⟨e, _, rfl⟩) | ⟨i, hi, rfl | ⟨e, _, rfl⟩⟩
    · exact Nat.zero_lt_succ _
    · exact Nat.zero_lt_succ _
    · show i + 1 < (K.nomsWith c).length + 1; omega
    · show i + 1 < (K.nomsWith c).length + 1; omega
  · intro f hf
    simp only [CG.init, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_range] at hf
    rcases hf with (rfl | ⟨e, he, rfl⟩) | ⟨i, _, rfl | ⟨e, he, rfl⟩⟩
    · exact (nnf_sem I c x).2 hc
    · exact TB.gci_sound hT x e he
    · show I.nm _ (π (i + 1))
      simp only [π, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact (Classical.choose_spec (hN _)).1
    · exact TB.gci_sound hT _ e he

/-- Accept a candidate graph if it is a model of K with c at node 0 -/
def Graph.verdict? (K : KB) (c : Concept) (g : Graph) : Option (KVerdict K c) :=
  if hr : 0 < g.n then
    if hc : (g.holds K.rbox c 0 && Graph.check K g) = true then
      some (.sat g 0 (by
        simp only [Bool.and_eq_true] at hc
        exact ⟨_, Graph.check_sound K g hc.2, ⟨0, hr⟩, (Graph.holds_iff _ _ c ⟨0, hr⟩).1 hc.1⟩))
    else none
  else none

/-- Everything that depends only on the knowledge base (v0.20). Callers with many questions about
one knowledge base compute it once -/
structure Prep (K : KB) where
  T : TB
  X : FCtx
  sound : ∀ {I : Interp}, K.Models I → T.Sound I

def KB.prep (K : KB) (memo : Bool := true) : Prep K :=
  let T := K.absorb
  if memo then { T := T.index, X := FCtx.make K T true, sound := fun h => TB.index_sound (KB.absorb_sound h) }
  else { T, X := FCtx.make K T, sound := KB.absorb_sound }

/-- One search; `retry` answers if the search ends with a graph that gives no model -/
def isSatWith (K : KB) (c : Concept) (fuel : Nat) (P : Prep K) (memo easy : Bool) (retry : Unit → KVerdict K c) : KVerdict K c :=
  let T := P.T
  let X := { P.X.withRoles K.rbox c with easy, memo }
  match h : runJump K T (findStep K T X) {} fuel (CG.init K T c) memo FState.note with
  | .unsat => .unsat fun ⟨_, hI, _, hc⟩ =>
    runJump_sound hI (P.sound hI) (findStep K T X) {} _ _ _ _ h (CG.init_inv hI (P.sound hI) hc)
  | .sat t =>
    let fin (g0 : Graph) := fixDefs K.rbox K.defs (K.defs.length + 1)
      (transClose K.rbox ((g0.n + 1) * (K.rbox.chains.length + 1)) g0.joinVals)
    let chains := !K.rbox.chains.isEmpty
    match (fin (t.toGraph chains)).verdict? K c with
    | some v => v
    | none => match (fin (t.toGraphCopy chains)).verdict? K c with
      | some v => v
      | none =>
        -- Large and slow to check, and useful only for the v0.14 role axioms
        let third := if K.rbox.disj.isEmpty && !t.facts.any (·.2.usesSelf) then none
          else (fin (t.toGraphUnroll chains)).verdict? K c
        match third with
        | some v => v
        | none => retry ()
  | .unknown => .unknown "out of fuel, or the reasoner proposed an invalid step"

/-- The two orders of the disjuncts can lead to different graphs, so the second is a second chance -/
def isSatI (K : KB) (c : Concept) (fuel : Nat := defaultFuel) (memo : Bool := true) (P : Prep K := K.prep memo) : KVerdict K c :=
  isSatWith K c fuel P memo true fun _ => isSatWith K c fuel P memo false fun _ =>
    .unknown "the model built by the reasoner failed the check (a reasoner bug, cyclic definitions, or only infinite models exist)"

def isSubI (K : KB) (c d : Concept) (fuel : Nat := defaultFuel) (memo : Bool := true) (P : Prep K := K.prep memo) : KSubVerdict K c d :=
  match isSatI K (c ⊓ ∼d) fuel memo P with
  | .unsat h => .yes ((KB.sub_iff K c d).2 h)
  | .sat g root h => .no g root fun hs => (KB.sub_iff K c d).1 hs h
  | .unknown why => .unknown why

end Dali
