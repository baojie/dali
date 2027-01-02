import Std.Data.HashSet
import Std.Data.TreeSet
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
  /-- E = ∃r.D or ≥n r.D is on i, so i has an r-neighbor, and C was absorbed into the domain of s,
  where r(x, y) → s(x, y) (v0.24). This does not wait for the neighbor -/
  | domE (e : Concept) (s : Role)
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

/-- A role with a neighbor at every node that has the concept -/
def Concept.asks : Concept → Option Role
  | .ex r _ => some r
  | .atLeast (_+1) r _ => some r
  | _ => none

def Why.ok (K : KB) (T : TB) (g : CG) (i : Nat) (c : Concept) : Why → Bool
  | .andL d => g.has i (c ⊓ d)
  | .andR d => g.has i (d ⊓ c)
  | .lazy a => g.has i a && (T.lazy a).contains c
  | .dom y r => g.nbr K.rbox i r y && (T.domOf r).contains c
  | .domE e s => g.has i e && (T.domOf s).contains c && match e.asks with
    | some r => (upF K.rbox r).contains s
    | none => false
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
  /-- ∃r.{o} is on i and {o} on j: j is the only element of {o}, so it is the r-successor; add the edge
from i to j (v0.38) -/
  | nomLink (i : Nat) (r : Role) (j : Nat) (o : String)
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
  /-- Both C and ¬C are on i, or C and the negation normal form of ¬C (v0.24) -/
  | clash (i : Nat) (c : Concept)
  /-- i is recorded as distinct from itself -/
  | clashNeq (i : Nat)
  /-- ≤n r.C is on i, and ys are more than n pairwise-distinct r-neighbors of i that belong to C -/
  | clashLe (i n : Nat) (r : Role) (c : Concept) (ys : List Nat)
  /-- Everything in the learned conflict k is in the graph, with its nodes moved by `to` (v0.24) -/
  | known (k : Nat) (to : List (Nat × Nat))
  /-- Leave node numbers up to n unused, where a refutation has dropped the steps that made them (v0.24) -/
  | grow (n : Nat)
  /-- ≥m r.C and ≤n r.C are on i, and n < m (v0.24) -/
  | clashNum (i m n : Nat) (r : Role) (c : Concept)
  /-- ≥n r.C and ∀r.D for each D in ds are on i, these are data literals, and fewer than n values
  satisfy them (v0.26) -/
  | clashFew (i n : Nat) (r : Role) (c : Concept) (ds : List Concept)
  /-- No rule is applicable -/
  | done
  deriving Repr

/-- The concept a data literal stands for -/
def DLit.concept (l : DLit) : Concept := if l.1 then .data l.2 else ∼(.data l.2)

/-- The data literals of a conjunction of them (v0.26) -/
def Concept.dlits : Concept → Option (List DLit)
  | .data a => some [(true, a)]
  | .neg (.data a) => some [(false, a)]
  | .and c d => match c.dlits, d.dlits with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | .top => some []
  | _ => none

def dlitsAll : List Concept → Option (List DLit)
  | [] => some []
  | c :: cs => match c.dlits, dlitsAll cs with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- The literals of ≥n r.C with ∀r.D for each D in ds, if fewer than n values satisfy them -/
def fewValues (n : Nat) (c : Concept) (ds : List Concept) : Bool :=
  match dlitsAll (c :: ds) with
  | some ls => ls.any (·.1) && (match allValues ls with | some vs => decide (vs.length < n) | none => false)
  | none => false

inductive Out where
  | clash
  | one (g : CG)
  | two (g1 g2 : CG)
  | done
  /-- The proposed justification does not hold -/
  | bad

/-- The node that i moves to. Unlisted nodes stay -/
def moved (to : List (Nat × Nat)) (i : Nat) : Nat := (to.lookup i).getD i

/-- Does the graph contain all of a learned conflict, with its nodes moved? -/
def CG.covers (g : CG) (G : NoGood) (to : List (Nat × Nat)) : Bool :=
  G.facts.all (fun f => g.has (moved to f.1) f.2) &&
  G.edges.all (fun e => g.hasE (moved to e.1) e.2.1 (moved to e.2.2)) &&
  G.neq.all fun p => g.neq.contains (moved to p.1, moved to p.2)

/-- `CG.covers` in two parts, for the search -/
def CG.coversFacts (g : CG) (G : NoGood) (to : List (Nat × Nat)) : Bool :=
  G.facts.all (fun f => g.has (moved to f.1) f.2)
def CG.coversRest (g : CG) (G : NoGood) (to : List (Nat × Nat)) : Bool :=
  G.edges.all (fun e => g.hasE (moved to e.1) e.2.1 (moved to e.2.2)) &&
  G.neq.all fun p => g.neq.contains (moved to p.1, moved to p.2)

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
  | .nomLink i r j o =>
    if i < g.size ∧ j < g.size ∧ g.has i (.ex r (.nom o)) = true ∧ g.has j (.nom o) = true
    then .one (g.addEdge i r j) else .bad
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
  | .clash i c => if g.has i c = true ∧ (g.has i (∼c) || g.has i (nnf (∼c))) = true then .clash else .bad
  | .clashNeq i => if g.neq.contains (i, i) = true then .clash else .bad
  | .clashLe i n r c ys =>
    if g.has i (.atMost n r c) = true ∧ n < ys.length ∧
      ys.all (fun y => g.has y c && g.nbr K.rbox i r y) = true ∧ g.pairNeq ys = true
    then .clash else .bad
  | .known k to => match T.known[k]? with
    | some (some G) => if g.covers G to = true then .clash else .bad
    | _ => .bad
  | .clashNum i m n r c =>
    if g.has i (.atLeast m r c) = true ∧ g.has i (.atMost n r c) = true ∧ n < m then .clash else .bad
  | .clashFew i n r c ds =>
    if g.has i (.atLeast n r c) = true ∧ ds.all (fun d => g.has i (.all r d)) = true ∧ fewValues n c ds = true
    then .clash else .bad
  | .grow n => if g.size ≤ n then .one { g with size := n } else .bad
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

theorem asks_sound {e : Concept} {r : Role} {x : I.Δ} (h : e.asks = some r) (hx : e.sem I x) :
    ∃ y, I.role r x y := by
  match e, h with
  | .ex r _, h =>
    simp only [Concept.asks, Option.some.injEq] at h; subst h
    obtain ⟨y, hr, _⟩ := hx; exact ⟨y, hr⟩
  | .atLeast (n+1) r _, h =>
    simp only [Concept.asks, Option.some.injEq] at h; subst h
    obtain ⟨l, _, hl, hs⟩ := hx
    cases l with
    | nil => simp at hl
    | cons y l => exact ⟨y, (hs y (by simp)).1⟩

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
  | domE e s =>
    simp only [Why.ok, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    split at h3
    · rename_i r hr
      obtain ⟨y, hy⟩ := asks_sound hr (hf h1)
      exact TB.domOf_sound hT (upF_sound hI.2.2.1 (List.contains_iff_mem.1 h3) _ _ hy) c h2
    · simp at h3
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

theorem dlits_sem {I : Interp} {x : I.Δ} : ∀ {c : Concept} {ls : List DLit}, c.dlits = some ls → c.sem I x →
    ∀ l ∈ ls, (DLit.concept l).sem I x
  | .data a, ls, h, hc, l, hl => by
    cases h; simp only [List.mem_singleton] at hl; subst hl; simpa [DLit.concept] using hc
  | .neg (.data a), ls, h, hc, l, hl => by
    cases h; simp only [List.mem_singleton] at hl; subst hl; simpa [DLit.concept] using hc
  | .and c d, ls, h, hc, l, hl => by
    simp only [Concept.dlits] at h
    split at h
    · rename_i a b ha hb
      cases h
      rcases List.mem_append.1 hl with hl | hl
      · exact dlits_sem ha hc.1 l hl
      · exact dlits_sem hb hc.2 l hl
    · cases h
  | .top, ls, h, _, l, hl => by cases h; cases hl

theorem dlitsAll_sem {I : Interp} {x : I.Δ} : ∀ {cs : List Concept} {ls : List DLit}, dlitsAll cs = some ls →
    (∀ c ∈ cs, c.sem I x) → ∀ l ∈ ls, (DLit.concept l).sem I x
  | [], ls, h, _, l, hl => by cases h; cases hl
  | c :: cs, ls, h, hc, l, hl => by
    simp only [dlitsAll] at h
    split at h
    · rename_i a b ha hb
      cases h
      rcases List.mem_append.1 hl with hl | hl
      · exact dlits_sem ha (hc c List.mem_cons_self) l hl
      · exact dlitsAll_sem hb (fun c' h' => hc c' (List.mem_cons_of_mem _ h')) l hl
    · cases h

theorem nodup_map_on {α β : Type} {f : α → β} : ∀ {l : List α},
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hn => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) hn.2⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    exact hn.1 (h b (List.mem_cons_of_mem _ hb) a List.mem_cons_self he ▸ hb)

theorem nodup_length_le {α : Type} [DecidableEq α] : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hn, h => by
    rw [List.nodup_cons] at hn
    have ha := h a List.mem_cons_self
    have := nodup_length_le (m := m.erase a) hn.2 fun x hx =>
      (List.mem_erase_of_ne (fun e : x = a => hn.1 (by rw [← e]; exact hx))).2 (h x (List.mem_cons_of_mem _ hx))
    rw [List.length_erase_of_mem ha] at this
    have : 0 < m.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

/-- Literals that hold at x, one of them positive, give x a value that satisfies all of them -/
theorem holds_of_sem {I : Interp} {x : I.Δ} {ls : List DLit} (hall : ∀ l ∈ ls, (DLit.concept l).sem I x)
    (hpos : ls.any (·.1) = true) : ∃ v, I.val x = some v ∧ holdsAll ls v = true := by
  obtain ⟨⟨b, a⟩, hl, hb⟩ := List.any_eq_true.1 hpos
  simp only at hb; subst hb
  obtain ⟨v, hv, _⟩ := (by simpa [DLit.concept] using hall _ hl : (Concept.data a).sem I x)
  refine ⟨v, hv, List.all_eq_true.2 ?_⟩
  rintro ⟨b, a'⟩ hl'
  have hs := hall _ hl'
  cases b
  · simp only [DLit.concept, Bool.false_eq_true, ite_false, sem] at hs
    cases hm : a'.mem v with
    | false => rfl
    | true => exact absurd ⟨v, hv, hm⟩ hs
  · simp only [DLit.concept, ite_true, sem] at hs
    obtain ⟨w, hw, hm⟩ := hs
    rw [hv] at hw; cases hw
    simp [hm]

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
  | nomLink i r j o =>
    simp only [exec]; split
    · rename_i h
      obtain ⟨hi, hj, h1, h2⟩ := h
      obtain ⟨x, _, hu⟩ := hI.2.2.2.1 o
      obtain ⟨y, hy, hny⟩ := hf h1
      refine addEdge_inv hi hj hw hr ?_
      rw [(hu _ (hf h2)).trans (hu _ hny).symm]
      exact hy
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
    · rename_i h
      rcases Bool.or_eq_true_iff.1 h.2 with h' | h'
      · exact hf h' (hf h.1)
      · exact (nnf_sem I _ _).1 (hf h') (hf h.1)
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
  | known k to =>
    simp only [exec]; split
    · split
      · rename_i G hk h
        simp only [CG.covers, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, CG.has, CG.hasE] at h
        exact hT.2.2.2.2 k G hk (fun i => π (moved to i)) ⟨fun f hf => hr.1 _ (h.1.1 f hf),
          fun e he => hr.2.1 _ (h.1.2 e he), fun p hp => hr.2.2 _ (h.2 p hp)⟩
      · trivial
    · trivial
  | clashNum i m n r c =>
    simp only [exec]; split
    · rename_i h
      obtain ⟨l, hn, hl, hs⟩ := hf h.1
      have := hf h.2.1 l hn hs
      omega
    · trivial
  | clashFew i n r c ds =>
    simp only [exec]; split
    · rename_i h
      obtain ⟨hge, hds, hfew⟩ := h
      simp only [List.all_eq_true] at hds
      obtain ⟨l, hnd, hn, hs⟩ := hf hge
      unfold fewValues at hfew
      split at hfew
      · rename_i ls hls
        simp only [Bool.and_eq_true] at hfew
        obtain ⟨hpos, hvs⟩ := hfew
        split at hvs
        · rename_i vs hall
          have hlt : vs.length < n := of_decide_eq_true hvs
          -- every element of l has a value that satisfies the literals
          have hval : ∀ y ∈ l, ∃ v, I.val y = some v ∧ holdsAll ls v = true := fun y hy =>
            holds_of_sem (dlitsAll_sem hls (by
              intro d hd
              rcases List.mem_cons.1 hd with rfl | hd
              · exact (hs y hy).2
              · exact hf (hds d hd) y (hs y hy).1)) hpos
          let f := fun (y : I.Δ) => (I.val y).getD default
          have hnd' : (l.map f).Nodup := by
            refine nodup_map_on ?_ hnd
            intro x hx y hy hxy
            obtain ⟨vx, hx', _⟩ := hval x hx
            obtain ⟨vy, hy', _⟩ := hval y hy
            simp only [f, hx', hy', Option.getD_some] at hxy
            subst hxy
            exact hI.2.2.2.2 x y vx hx' hy'
          have hsub : ∀ w ∈ l.map f, w ∈ vs := by
            intro w hw
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
            obtain ⟨v, hv, hh⟩ := hval y hy
            simp only [f, hv, Option.getD_some]
            exact allValues_mem hall hh
          have := nodup_length_le hnd' hsub
          rw [List.length_map] at this
          omega
        · cases hvs
      · cases hfew
    · trivial
  | grow n =>
    simp only [exec]; split
    · rename_i h
      exact ⟨⟨fun f hf => Nat.lt_of_lt_of_le (hw.1 f hf) h,
        fun e he => ⟨Nat.lt_of_lt_of_le (hw.2.1 e he).1 h, Nat.lt_of_lt_of_le (hw.2.1 e he).2 h⟩,
        fun p hp => ⟨Nat.lt_of_lt_of_le (hw.2.2 p hp).1 h, Nat.lt_of_lt_of_le (hw.2.2 p hp).2 h⟩⟩, π, hr⟩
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
  | .nomLink i r j o => .nomLink (f i) r (f j) o
  | .clashSelf i r => .clashSelf (f i) r
  | .clashDisj i j r s => .clashDisj (f i) (f j) r s
  | .clashData i ls => .clashData (f i) ls
  | .valMerge a b v => .valMerge (f a) (f b) v
  | .clashBot i => .clashBot (f i)
  | .clash i c => .clash (f i) c
  | .clashNeq i => .clashNeq (f i)
  | .clashLe i n r c ys => .clashLe (f i) n r c (ys.map f)
  | .known k to => .known k (to.map fun p => (p.1, f p.2))
  | .clashNum i m n r c => .clashNum (f i) m n r c
  | .clashFew i n r c ds => .clashFew (f i) n r c ds
  | .grow n => .grow n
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

/-- Dedupe of the dependency lists, as `List.eraseDups`, in one pass with a set once the list is long (v0.38).
The kernel keeps `dedupNatRef`; the compiler uses `dedupNatSet`, proved equal. -/
def dedupNatLoop : List Nat → List Nat → Std.HashSet Nat → List Nat
  | [], bs, _ => bs.reverse
  | a :: as, bs, S => if S.contains a then dedupNatLoop as bs S else dedupNatLoop as (a :: bs) (S.insert a)

def dedupNatRef (l : List Nat) : List Nat := l.eraseDups

def dedupNatSet (l : List Nat) : List Nat :=
  if l.length < 16 then l.eraseDups else dedupNatLoop l [] {}

theorem dedupNatLoop_eq : ∀ (l bs : List Nat) (S : Std.HashSet Nat),
    (∀ x, S.contains x = bs.contains x) → dedupNatLoop l bs S = List.eraseDupsBy.loop (· == ·) l bs
  | [], bs, S, _ => by simp [dedupNatLoop, List.eraseDupsBy.loop]
  | a :: as, bs, S, h => by
    simp only [dedupNatLoop, List.eraseDupsBy.loop]
    have hc : bs.any (a == ·) = S.contains a := by
      rw [h]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.contains_iff_mem, beq_iff_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hx; exact ⟨a, hx, rfl⟩
    rw [hc]
    cases hS : S.contains a
    · simp only [Bool.false_eq_true, ite_false]
      apply dedupNatLoop_eq
      intro x
      rw [Std.HashSet.contains_insert]
      simp only [List.contains_cons]
      rw [h x]; congr 1; cases hax : (a == x) <;> cases hxa : (x == a) <;> simp_all
    · simp only [ite_true]
      exact dedupNatLoop_eq as bs S h

theorem dedupNatRef_eq_dedupNatSet : @dedupNatRef = @dedupNatSet := by
  funext l
  unfold dedupNatRef dedupNatSet
  split
  · rfl
  · unfold List.eraseDups List.eraseDupsBy
    exact (dedupNatLoop_eq l [] {} (by simp)).symm

@[csimp] theorem dedupNatRef_eq_dedupNatSet' : @dedupNatRef = @dedupNatSet := dedupNatRef_eq_dedupNatSet

def _root_.List.dedupNat (l : List Nat) : List Nat := dedupNatRef l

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
  (getLabel ls (.neq i j) ++ getLabel ls (.neq j i)).dedupNat

def neighborDeps (K : KB) (g : CG) (ls : Labels) (i : Nat) (r : Role) (j : Nat) : Dependencies :=
  match g.edges.find? (fun e =>
    (e.1 == i && e.2.2 == j && (upF K.rbox e.2.1).contains r) ||
    (e.1 == j && e.2.2 == i && (upB K.rbox e.2.1).contains r)) with
  | some e => edgeLabel ls e.1 e.2.1 e.2.2
  | none => []

def actionDeps (K : KB) (T : TB) (g : CG) (ls : Labels) : Act → Dependencies
  | .add i c (.andL d) => labelOf ls i (c ⊓ d)
  | .add i c (.andR d) => labelOf ls i (d ⊓ c)
  | .add i _ (.lazy a) => labelOf ls i a
  | .add i _ (.dom j r) => neighborDeps K g ls i r j
  | .add i _ (.domE e _) => labelOf ls i e
  | .add i c (.allF j r s) => (labelOf ls j (.all s c) ++ edgeLabel ls j r i).dedupNat
  | .add i c (.allB j r s) => (labelOf ls j (.all s c) ++ edgeLabel ls i r j).dedupNat
  | .add i _ (.transF j r _ s d) => (labelOf ls j (.all s d) ++ edgeLabel ls j r i).dedupNat
  | .add i _ (.transB j r _ s d) => (labelOf ls j (.all s d) ++ edgeLabel ls i r j).dedupNat
  | .new i r c => labelOf ls i (.ex r c)
  | .ge i n r c => labelOf ls i (.atLeast n r c)
  | .br i c d | .brR i c d => labelOf ls i (c ⊔ d)
  | .choose i _ => getLabel ls (.node i)
  | .merge a b => (getLabel ls (.node a) ++ getLabel ls (.node b)).dedupNat
  | .nomMerge a b o => (labelOf ls a (.nom o) ++ labelOf ls b (.nom o)).dedupNat
  | .nomLink i r j o => (labelOf ls i (.ex r (.nom o)) ++ labelOf ls j (.nom o)).dedupNat
  | .chain x rs _ ys => ((x :: ys).zip (rs.zip ys)).flatMap (fun (i, r, j) =>
      neighborDeps K g ls i r j) |>.dedupNat
  | .selfEdge i r => labelOf ls i (.self r)
  | .clashSelf i r => (labelOf ls i (∼(.self r)) ++ neighborDeps K g ls i r i).dedupNat
  | .clashDisj i j r s => (neighborDeps K g ls i r j ++ neighborDeps K g ls i s j).dedupNat
  | .clashData i ds => (ds.flatMap fun l => labelOf ls i (DLit.concept l)).dedupNat
  | .valMerge a b v => (labelOf ls a (.data (.value v)) ++ labelOf ls b (.data (.value v))).dedupNat
  | .clashBot i => labelOf ls i .bot
  | .clash i c => (labelOf ls i c ++ labelOf ls i (if g.has i (∼c) then ∼c else nnf (∼c))).dedupNat
  | .clashNeq i => neqLabel ls i i
  | .clashLe i n r c ys =>
    (labelOf ls i (.atMost n r c) ++ ys.flatMap (fun y =>
      labelOf ls y c ++ neighborDeps K g ls i r y) ++
      ys.flatMap (fun y => ys.filter (· != y) |>.flatMap (neqLabel ls y))).dedupNat
  | .known k to => match T.known[k]? with
    | some (some G) => (G.facts.flatMap (fun f => labelOf ls (moved to f.1) f.2) ++
        G.edges.flatMap (fun e => edgeLabel ls (moved to e.1) e.2.1 (moved to e.2.2)) ++
        G.neq.flatMap (fun p => neqLabel ls (moved to p.1) (moved to p.2))).dedupNat
    | _ => []
  | .clashNum i m n r c => (labelOf ls i (.atLeast m r c) ++ labelOf ls i (.atMost n r c)).dedupNat
  | .clashFew i n r c ds => (labelOf ls i (.atLeast n r c) ++ ds.flatMap fun d => labelOf ls i (.all r d)).dedupNat
  | .grow _ => []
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
      let copied := (labelOf ls b f.2 ++ ds).dedupNat
      let old := labelOf ls f.1 f.2
      if g.has f.1 f.2 && old.length ≤ copied.length then old else copied
    | none => ds
  let edgeDeps := fun e => match merged with
    | some (a, b) =>
      let copied := ((g.edges.filter (fun old =>
        (CG.ren b a old.1, old.2.1, CG.ren b a old.2.2) == e)).flatMap
          (fun old => edgeLabel ls old.1 old.2.1 old.2.2) ++ ds).dedupNat
      let old := edgeLabel ls e.1 e.2.1 e.2.2
      if g.hasE e.1 e.2.1 e.2.2 && old.length ≤ copied.length then old else copied
    | none => ds
  let pairDeps := fun p => match merged with
    | some (a, b) =>
      let copied := ((g.neq.filter (fun old => (CG.ren b a old.1, CG.ren b a old.2) == p)).flatMap
        (fun old => neqLabel ls old.1 old.2) ++ ds).dedupNat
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

/-- The disjunctions (node, C ⊔ D) split in a refutation, at most `k` of them, from a walk over at
most `n` steps (v0.23). After jumps these are the ones that matter for the conflict -/
def Refutation.splits (known : Nat → List Refutation) : Nat → Nat → List Refutation → List (Nat × Concept) → List (Nat × Concept)
  | 0, _, _, acc => acc
  | _, _, [], acc => acc
  | n+1, k, p :: ps, acc =>
    if acc.length ≥ k then acc else match p with
    | .close (.known i _) => splits known n k (known i ++ ps) acc
    | .close _ => splits known n k ps acc
    | .step _ _ p => splits known n k (p :: ps) acc
    | .split a p q => splits known n k (p :: q :: ps) <| match a with
      | .br i c d | .brR i c d => (i, .or c d) :: acc
      | _ => acc

/-- Dependency-directed search. A jump is only a proposal: rebuilding must succeed, and
`runJump` independently checks the complete resulting tree before reporting unsatisfiability.
Branch identifiers decrease with fuel, so no ancestor shares an identifier with a descendant.
Semantic branching uses a checked choose/split tree. The optional cache replays only a closed
left-branch refutation on the right; open graphs and unknowns are never cached. -/
def searchJumpWith {σ : Type} (options : SearchOptions) (K : KB) (T : TB) (find : σ → CG → Act × σ) :
    Nat → σ → CG → Labels → Dependencies → JumpResult
  | 0, _, _, _, _ => .unknown
  | n+1, st, g, ls, active =>
    let (a, st) := find st g
    let ds := actionDeps K T g ls a
    match exec K T g a with
    | .clash => .unsat (.close a) ds
    | .one g' => match searchJumpWith options K T find n st g' (extendLabels ls g g' ds a) active with
      | .unsat p deps => .unsat (.step a g.size p) deps
      | r => r
    | .two g1 g2 =>
      let branch := n+1
      let next := branch :: active
      let labels := (branch :: ds).dedupNat
      match searchJumpWith options K T find n st g1 (extendLabels ls g g1 labels a) next with
      | .unsat p dp =>
        let jump := if dp.contains branch then none else p.rebuild K T g
        match jump with
        | some p' => .unsat p' dp
        | none =>
          let right := match a with
            | .br i c _ => if options.semantic then g2.add i (nnf (∼c)) else g2
            | _ => g2
          let cached := if options.cache then p.rebuild K T right else none
          let result := match cached with
            | some q => JumpResult.unsat q next
            | none => searchJumpWith options K T find n st right (extendLabels ls g right labels a) next
          match result with
          | .unsat q dq =>
            let jump := if dq.contains branch then none else q.rebuild K T g
            match jump with
            | some q' => .unsat q' dq
            | none =>
              let proof := match a with
                | .br i c _ => if options.semantic then
                    .split (.choose i c) p (.split a p q) else .split a p q
                | _ => .split a p q
              .unsat proof ((dp ++ dq).dedupNat.filter (· != branch))
          | r => r
      | r => r
    | .done => .sat g
    | .bad => .unknown

def searchJump (K : KB) (T : TB) (find : CG → Act) (n : Nat) (g : CG) :=
  searchJumpWith {} K T (fun (_ : Unit) g => (find g, ())) n () g

/-- Verified boundary around the untrusted dependency-directed search. -/
def runJump {σ : Type} (K : KB) (T : TB) (find : σ → CG → Act × σ) (st : σ) (fuel : Nat) (g : CG) : GRes :=
  match searchJumpWith {} K T find fuel st g [] [] with
  | .unsat p _ => if p.check K T g then .unsat else .unknown
  | .sat g' => .sat g'
  | .unknown => .unknown

theorem runJump_sound {σ : Type} {K : KB} {T : TB} {I : Interp} (hI : K.Models I) (hT : T.Sound I)
    (find : σ → CG → Act × σ) (st : σ) (n : Nat) (g : CG) :
    runJump K T find st n g = .unsat → ¬ g.Inv I := by
  unfold runJump
  split
  · split
    · intro _; exact Refutation.check_sound hI hT _ g ‹_›
    · simp
  · simp
  · simp

/-! ## Learning from conflicts (v0.24)

A closed branch is analyzed backwards: which facts, edges and inequalities of the graph did its
refutation use? A step that made nothing of this is dropped from the refutation. A split whose new
fact was not used needs no second branch. What was used is remembered as a `NoGood`, and every later
graph that contains it closes at once. None of the analysis is trusted: each `NoGood` is a small graph
whose refutation is replayed (`TB.learn`) before the final refutation may refer to it. -/

namespace NoGood

def graph (G : NoGood) (size : Nat) : CG := { facts := G.facts, edges := G.edges, neq := G.neq, size }

def wf (G : NoGood) (size : Nat) : Bool :=
  G.facts.all (·.1 < size) && G.edges.all (fun e => e.1 < size && e.2.2 < size) &&
  G.neq.all fun p => p.1 < size && p.2 < size

end NoGood

/-- Replay the refutation of a conflict -/
def NoGood.proved (K : KB) (T : TB) (G : NoGood) (size : Nat) (p : Refutation) : Bool :=
  G.wf size && p.check K T (G.graph size)

theorem NoGood.proved_sound {K : KB} {T : TB} {I : Interp} (hI : K.Models I) (hT : T.Sound I)
    {G : NoGood} {size : Nat} {p : Refutation} (h : G.proved K T size p = true) (π : Nat → I.Δ) : ¬ G.Real I π := by
  intro hr
  rw [proved, Bool.and_eq_true] at h
  obtain ⟨hw, hp⟩ := h
  refine Refutation.check_sound hI hT _ _ hp ⟨?_, π, hr⟩
  simpa [NoGood.wf, CG.WF, NoGood.graph, and_assoc] using hw

/-- Add a conflict after replaying its refutation. A conflict that fails keeps its number, so that
the numbers of the others stay right -/
def TB.learn (K : KB) (T : TB) (G : NoGood) (size : Nat) (p : Refutation) : TB :=
  { T with known := T.known.push (if G.proved K T size p then some G else none) }

theorem TB.learn_sound {K : KB} {T : TB} {I : Interp} (hI : K.Models I) (hT : T.Sound I)
    (G : NoGood) (size : Nat) (p : Refutation) : (T.learn K G size p).Sound I := by
  refine ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, fun k G' hk π => ?_⟩
  simp only [learn, Array.getElem?_push] at hk
  split at hk
  · split at hk
    · rename_i h
      simp only [Option.some.injEq] at hk
      exact hk ▸ NoGood.proved_sound hI hT h π
    · simp at hk
  · exact hT.2.2.2.2 k G' hk π

theorem TB.learnAll_sound {K : KB} {I : Interp} (hI : K.Models I) (l : List (NoGood × Nat × Refutation)) :
    ∀ {T : TB}, T.Sound I → (l.foldl (fun T e => T.learn K e.1 e.2.1 e.2.2) T).Sound I := by
  induction l with
  | nil => intro T hT; exact hT
  | cons e l ih => intro T hT; exact ih (TB.learn_sound hI hT _ _ _)

/-- A hash that looks a few levels into the concept -/
def Concept.deep : Nat → Concept → UInt64
  | 0, _ => 7
  | _, .atom a => mixHash 1 a.hash
  | _, .nom a => mixHash 2 a.hash
  | n+1, .neg c => mixHash 3 (c.deep n)
  | n+1, .and c d => mixHash (mixHash 4 (c.deep n)) (d.deep n)
  | n+1, .or c d => mixHash (mixHash 5 (c.deep n)) (d.deep n)
  | n+1, .ex r c => mixHash (mixHash 6 r.hash) (c.deep n)
  | n+1, .all r c => mixHash (mixHash 8 r.hash) (c.deep n)
  | n+1, .atLeast k r c => mixHash (mixHash (mixHash 9 k.toUInt64) r.hash) (c.deep n)
  | n+1, .atMost k r c => mixHash (mixHash (mixHash 10 k.toUInt64) r.hash) (c.deep n)
  | _, .self r => mixHash 11 r.hash
  | _, _ => 12

def LabelKey.hash : LabelKey → UInt64
  | .fact i c => mixHash i.toUInt64 (c.deep 4)
  | .edge i r j => mixHash (mixHash i.toUInt64 j.toUInt64) r.hash
  | .node i => i.toUInt64
  | .neq i j => mixHash (mixHash i.toUInt64 j.toUInt64) 13

def LabelKey.inGraph (g : CG) : LabelKey → Bool
  | .fact i c => g.has i c
  | .edge i r j => g.hasE i r j
  | .node i => i < g.size
  | .neq i j => g.neq.contains (i, j)

def NoGood.keys (G : NoGood) (to : List (Nat × Nat) := []) : List LabelKey :=
  G.facts.map (fun f => .fact (moved to f.1) f.2) ++
  G.edges.map (fun e => .edge (moved to e.1) e.2.1 (moved to e.2.2)) ++
  G.neq.map fun p => .neq (moved to p.1) (moved to p.2)

/-- The only node of a conflict -/
def NoGood.single (G : NoGood) : Option Nat := match G.facts with
  | [] => none
  | f :: l => if G.edges.isEmpty && G.neq.isEmpty && l.all (·.1 == f.1) then some f.1 else none

def NoGood.ofKeys (l : List LabelKey) : NoGood where
  facts := l.filterMap fun | .fact i c => some (i, c) | _ => none
  edges := l.filterMap fun | .edge i r j => some (i, r, j) | _ => none
  neq := l.filterMap fun | .neq i j => some (i, j) | _ => none

/-- The edge that makes j an r-neighbor of i -/
def neighborNeeds (K : KB) (g : CG) (i : Nat) (r : Role) (j : Nat) : List LabelKey :=
  match g.edges.find? (fun e =>
    (e.1 == i && e.2.2 == j && (upF K.rbox e.2.1).contains r) ||
    (e.1 == j && e.2.2 == i && (upB K.rbox e.2.1).contains r)) with
  | some e => [.edge e.1 e.2.1 e.2.2]
  | none => []

/-- What a step uses -/
def Act.needs (K : KB) (T : TB) (g : CG) : Act → List LabelKey
  | .add i c (.andL d) => [.fact i (c ⊓ d)]
  | .add i c (.andR d) => [.fact i (d ⊓ c)]
  | .add i _ (.lazy a) => [.fact i a]
  | .add i _ (.dom j r) => neighborNeeds K g i r j
  | .add i _ (.domE e _) => [.fact i e]
  | .add i c (.allF j r s) => [.fact j (.all s c), .edge j r i]
  | .add i c (.allB j r s) => [.fact j (.all s c), .edge i r j]
  | .add i _ (.transF j r _ s d) => [.fact j (.all s d), .edge j r i]
  | .add i _ (.transB j r _ s d) => [.fact j (.all s d), .edge i r j]
  | .new i r c => [.fact i (.ex r c)]
  | .ge i n r c => [.fact i (.atLeast n r c)]
  | .br i c d | .brR i c d => [.fact i (c ⊔ d)]
  | .choose i _ => [.node i]
  | .merge a b => [.node a, .node b]
  | .nomMerge a b o => [.fact a (.nom o), .fact b (.nom o)]
  | .nomLink i r j o => [.fact i (.ex r (.nom o)), .fact j (.nom o)]
  | .chain x rs _ ys => ((x :: ys).zip (rs.zip ys)).flatMap fun (i, r, j) => neighborNeeds K g i r j
  | .selfEdge i r => [.fact i (.self r)]
  | .clashSelf i r => .fact i (∼(.self r)) :: neighborNeeds K g i r i
  | .clashDisj i j r s => neighborNeeds K g i r j ++ neighborNeeds K g i s j
  | .clashData i ds => ds.map fun l => .fact i (DLit.concept l)
  | .valMerge a b v => [.fact a (.data (.value v)), .fact b (.data (.value v))]
  | .clashBot i => [.fact i .bot]
  | .clash i c => [.fact i c, .fact i (if g.has i (∼c) then ∼c else nnf (∼c))]
  | .clashNeq i => [.neq i i]
  | .clashLe i n r c ys =>
    .fact i (.atMost n r c) :: ys.flatMap (fun y => .fact y c :: neighborNeeds K g i r y) ++
      ys.flatMap fun y => ys.filterMap fun z => if y < z then
        some (if g.neq.contains (y, z) then .neq y z else .neq z y) else none
  | .known k to => match T.known[k]? with
    | some (some G) => G.keys to
    | _ => []
  | .clashNum i m n r c => [.fact i (.atLeast m r c), .fact i (.atMost n r c)]
  | .clashFew i n r c ds => .fact i (.atLeast n r c) :: ds.map fun d => .fact i (.all r d)
  | .grow _ => []
  | .done => []

/-- What l' has in front of l, when l' is l with entries put in front -/
def newPrefix {α : Type} (l' l : List α) : List α := l'.take (l'.length - l.length)

/-- `newPrefix` without counting: walk l' until the rest is l itself in memory, which then is the
same list, so the entries walked are the prefix; if l is never met, count as `newPrefix` does (v0.55) -/
unsafe def newPrefixUnsafe {α : Type} (l' l : List α) : List α :=
  let rec go (acc : Array α) : List α → Option (List α)
    | x => if ptrAddrUnsafe x == ptrAddrUnsafe l then some acc.toList else match x with
      | a :: t => go (acc.push a) t
      | [] => none
  (go #[] l').getD (l'.take (l'.length - l.length))

attribute [implemented_by newPrefixUnsafe] newPrefix

/-- What the step from g to g' put into the graph -/
def CG.delta (g g' : CG) : Act → List LabelKey
  -- Most steps add one fact; counting a long list for them is slow
  | .add .. | .br .. | .brR .. | .choose .. => (g'.facts.take 1).map fun f => .fact f.1 f.2
  | _ =>
  (newPrefix g'.facts g.facts).map (fun f => .fact f.1 f.2) ++
  (newPrefix g'.edges g.edges).map (fun e => .edge e.1 e.2.1 e.2.2) ++
  (newPrefix g'.neq g.neq).map (fun p => .neq p.1 p.2) ++
  (List.range' g.size (g'.size - g.size)).map .node

/-- `l` is used after the step a, which made `new`. What is used before it? `none`: nothing that the
step made is used -/
def usedBefore (K : KB) (T : TB) (g : CG) (a : Act) (new l : List LabelKey) : Option (List LabelKey) :=
  let (made, old) := l.partition fun k => new.contains k && !k.inGraph g
  if made.isEmpty then none else
  let merged := match a with
    | .merge a b | .nomMerge a b _ | .valMerge a b _ => some (a, b)
    | _ => none
  let copied := match merged with
    | none => []
    | some (a, b) => made.filterMap fun
      | .fact _ c => some (.fact b c)
      | .edge i r j => (g.edges.find? fun e => e.2.1 == r && CG.ren b a e.1 == i && CG.ren b a e.2.2 == j).map
          fun e => .edge e.1 e.2.1 e.2.2
      | .neq i j => (g.neq.find? fun p => CG.ren b a p.1 == i && CG.ren b a p.2 == j).map fun p => .neq p.1 p.2
      | .node _ => none
  some (union (union (a.needs K T g) copied) old)
where
  union (l old : List LabelKey) : List LabelKey := l.foldl (fun q k => if q.contains k then q else k :: q) old

/-- The conflicts learned so far, with their refutations and an index -/
structure Learned where
  T : TB
  proofs : Array (NoGood × Nat × Refutation) := #[]
  /-- Buckets of conflicts by the hash of each part -/
  tab : Array (List (LabelKey × Nat)) := #[]

/-- A learned conflict that the graph contains, given what is new in the graph. A conflict about one
node holds at every node, and is filed under node 0 -/
def Learned.hit (L : Learned) (g : CG) (new : List LabelKey) (pre : Nat → Concept → Bool := fun _ _ => true)
    (exact : Bool := false) : Option Act :=
  if L.tab.isEmpty then none else new.findSome? fun
    | .node _ => none
    | .fact i c => look (.fact i c) i <|> look (.fact 0 c) i
    | k => look k 0
where
  look (k : LabelKey) (i : Nat) : Option Act :=
    L.tab[slot k.hash L.tab.size]!.findSome? fun (k', n) =>
      if k' == k then match L.T.known[n]! with
        | some G =>
          let to := match G.single with | some j => if i == j then [] else [(j, i)] | none => []
          -- The facts from the label sets of the search state; the refutation is checked at the end (v0.56)
          if G.facts.all (fun f => pre (moved to f.1) f.2) && (exact || g.coversFacts G to) && g.coversRest G to
          then some (.known n to) else none
        | none => none
      else none

/-- Remember what a refutation used, and return a refutation that refers to it -/
def Learned.add (L : Learned) (size : Nat) (p : Refutation) (used : List LabelKey) : Refutation × Learned :=
  if (p matches .close _) || used.length > 40 then (p, L) else
  let G := NoGood.ofKeys used
  let n := L.proofs.size
  let tab := if L.tab.isEmpty then Array.replicate 8192 [] else L.tab
  let keys := if G.single.isSome then G.facts.map (fun f => .fact 0 f.2) else G.keys
  (.close (.known n []),
    { T := { L.T with known := L.T.known.push (some G) }, proofs := L.proofs.push (G, size, p)
      tab := keys.foldl (fun q k => q.modify (slot k.hash q.size) ((k, n) :: ·)) tab })

inductive LearnResult where
  | unsat (p : Refutation) (used : List LabelKey)
  | sat (g : CG)
  | unknown

/-- Search with learning. `new` is what the last step put into the graph -/
def searchLearn {σ : Type} (K : KB) (find : σ → CG → Act × σ) (note : σ → CG → List (Nat × Concept) → σ)
    (pre : σ → Nat → Concept → Bool := fun _ _ _ => true) (exact : Bool := false) :
    Nat → σ → CG → List LabelKey → Learned → LearnResult × Learned
  | 0, _, _, _, L => (.unknown, L)
  | n+1, st, g, new, L =>
    -- The step comes first: it brings the search state up to g, which `pre` reads (v0.56)
    let (a, st) := find st g
    match L.hit g new (pre st) exact with
    | some a => (.unsat (.close a) (a.needs K L.T g), L)
    | none =>
    match exec K L.T g a with
    | .clash => (.unsat (.close a) (a.needs K L.T g), L)
    | .one g' =>
      let new := g.delta g' a
      match searchLearn K find note pre exact n st g' new L with
      | (.unsat p used, L) => (match usedBefore K L.T g a new used with
        | none => .unsat p used
        | some before =>
          let p := Refutation.step a g.size p
          -- Keep the node numbers, although the steps that made some of them can be gone
          .unsat (if g'.size > g.size then .step (.grow g.size) g.size p else p) before, L)
      | r => r
    | .two g1 g2 =>
      let new := g.delta g1 a
      match searchLearn K find note pre exact n st g1 new L with
      | (.unsat p used, L) => match usedBefore K L.T g a new used with
        | none => (.unsat p used, L)
        | some before =>
          let hot := Refutation.splits (fun k => (L.proofs[k]?.map (·.2.2)).toList) 4000 16 [p] []
          let (p, L) := L.add g1.size p used
          let new := g.delta g2 a
          match searchLearn K find note pre exact n (note st g hot) g2 new L with
          | (.unsat q used, L) => match usedBefore K L.T g a new used with
            | none => (.unsat q used, L)
            | some before' =>
              let used := usedBefore.union before before'
              let (p, L) := L.add g.size (.split a p q) used
              (.unsat p used, L)
          | r => r
      | r => r
    | .done => (.sat g, L)
    | .bad => (.unknown, L)

/-- Verified boundary around the search with learning -/
def runLearn {σ : Type} (K : KB) (T : TB) (find : σ → CG → Act × σ) (st : σ) (fuel : Nat) (g : CG)
    (learn : Bool) (note : σ → CG → List (Nat × Concept) → σ)
    (pre : σ → Nat → Concept → Bool := fun _ _ _ => true) (exact : Bool := false) : GRes :=
  if !learn then runJump K T find st fuel g else
  match searchLearn K find note pre exact fuel st g [] { T } with
  | (.unsat p _, L) =>
    let T' := L.proofs.toList.foldl (fun T e => T.learn K e.1 e.2.1 e.2.2) T
    if p.check K T' g then .unsat else runJump K T find st fuel g
  | (.sat g', _) => .sat g'
  | (.unknown, _) => .unknown

theorem runLearn_sound {σ : Type} {K : KB} {T : TB} {I : Interp} (hI : K.Models I) (hT : T.Sound I)
    (find : σ → CG → Act × σ) (st : σ) (n : Nat) (g : CG) (learn : Bool)
    (note : σ → CG → List (Nat × Concept) → σ) (pre : σ → Nat → Concept → Bool) (exact : Bool) :
    runLearn K T find st n g learn note pre exact = .unsat → ¬ g.Inv I := by
  unfold runLearn
  dsimp only
  split
  · exact runJump_sound hI hT _ _ _ _
  · split
    · split
      · intro _; exact Refutation.check_sound hI (TB.learnAll_sound hI _ hT) _ g ‹_›
      · exact runJump_sound hI hT _ _ _ _
    · simp
    · simp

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

/-- What blocking depends on -/
structure Blocking where
  /-- There are role chains -/
  chains : Bool := false
  /-- There are no inverse roles and no chains (v0.24). Nothing travels upward then, so a node is
  blocked as soon as any earlier node, ancestor or not, has all of its label -/
  sub : Bool := false
  deriving Inhabited

def KB.blocking (K : KB) : Blocking :=
  { chains := !K.rbox.chains.isEmpty, sub := K.rbox.inv.isEmpty && K.rbox.chains.isEmpty }

/-- A hash of the first levels of a concept, for the label sets of the rule finder (v0.53) -/
def Concept.hashUpTo : Nat → Concept → UInt64
  | 0, _ => 7
  | _, .top => 1
  | _, .bot => 2
  | _, .atom a => mixHash 3 (hash a)
  | k+1, .neg c => mixHash 4 (c.hashUpTo k)
  | k+1, .and c d => mixHash 5 (mixHash (c.hashUpTo k) (d.hashUpTo k))
  | k+1, .or c d => mixHash 6 (mixHash (c.hashUpTo k) (d.hashUpTo k))
  | k+1, .ex r c => mixHash 8 (mixHash (hash r) (c.hashUpTo k))
  | k+1, .all r c => mixHash 9 (mixHash (hash r) (c.hashUpTo k))
  | k+1, .atLeast n r c => mixHash 10 (mixHash (hash n) (mixHash (hash r) (c.hashUpTo k)))
  | k+1, .atMost n r c => mixHash 11 (mixHash (hash n) (mixHash (hash r) (c.hashUpTo k)))
  | _, .nom a => mixHash 12 (hash a)
  | _, .self r => mixHash 13 (hash r)
  | _, .data _ => 14

instance : Hashable Concept := ⟨Concept.hashUpTo 4⟩

/-! A 64-bit signature of a label: one bit per concept, by its hash. A label can lie inside another
only if its signature does, so most candidate blockers are refused without walking the lists (v0.59).
The test is necessary for blocking, so the search takes the same steps. The kernel sees 0, which
refuses nothing. -/

def conceptBitRef (_ : Concept) : UInt64 := 0

def conceptBitFast (c : Concept) : UInt64 := 1 <<< (Concept.hashUpTo 4 c % 64)

@[implemented_by conceptBitFast]
def conceptBit (c : Concept) : UInt64 := conceptBitRef c

def labSig (l : List Concept) : UInt64 := l.foldl (fun s c => s ||| conceptBit c) 0

/-- Search upward from p for an ancestor that blocks j. If `pw` is true, use pairwise blocking
(when ≤ is present); otherwise use equality blocking -/
def findBlocker (sig : Array UInt64) (links : Nat → List (Bool × Role × Role × Concept)) (roots : List Nat) (pw : Bool) (lab : Array (List Concept)) (par : Array (Option Nat))
    (adj : Array (List (Bool × Role × Nat))) (j p : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, w =>
    let ok := sig[w]! == sig[j]! && !roots.contains w && !(lab[w]!.any Concept.isNom) && setEq lab[w]! lab[j]! &&
      setEq (links w) (links j) &&
      (!pw || match par[w]! with
        | some x' => setEq lab[x']! lab[p]! && setEq (View.sig adj x' w) (View.sig adj p j)
        | none => false)
    if ok then some w
    else match par[w]! with
      | some q => findBlocker sig links roots pw lab par adj j p n q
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

/-- Can w block j when there are no inverse roles? -/
def blocks (sig : Array UInt64) (lab : Array (List Concept)) (st : Array BSt) (w j : Nat) : Bool :=
  sig[j]! &&& sig[w]! == sig[j]! && st[w]! == .live && lab[j]!.all lab[w]!.contains

/-- Compute one entry without extending the shared prefix held by refresh. -/
def CG.statusAt (g : CG) (lab : Array (List Concept)) (par : Array (Option Nat))
    (adj : Array (List (Bool × Role × Nat))) (m : Blocking) (pw : Bool) (sig : Array UInt64) (st : Array BSt)
    (j : Nat) (dead root : Bool) : BSt :=
  let links := fun j => if m.chains then View.links lab par adj j else []
  if dead then .gone else if root then .live else match par[j]! with
    | none => .live
    | some p => match st[p]! with
      | .live => if lab[j]!.any Concept.isNom then .live else
        if m.sub then match (List.range j).find? (blocks sig lab st · j) with
          | some w => .blocked w
          | none => .live
        else match findBlocker sig links g.roots pw lab par adj j p (j + 1) p with
        | some w => .blocked w
        | none => .live
      | _ => .gone

/-- Append the state of node j to the states of the nodes before it. Nodes are numbered in creation
order, so a parent always comes first -/
def CG.status (g : CG) (lab : Array (List Concept)) (par : Array (Option Nat))
    (adj : Array (List (Bool × Role × Nat))) (m : Blocking) (pw : Bool) (sig : Array UInt64) (st : Array BSt)
    (j : Nat) : Array BSt :=
  st.push (g.statusAt lab par adj m pw sig st j (g.dead.contains j) (g.roots.contains j))

def CG.view (g : CG) (m : Blocking := {}) : View :=
  let lab := g.facts.foldl (fun a f => a.modify f.1 (f.2 :: ·)) (Array.replicate g.size [])
  let par := g.tree.foldl (fun a e => a.set! e.2 (some e.1)) (Array.replicate g.size none)
  let adj := g.edges.foldl (fun a e => (a.modify e.1 ((true, e.2.1, e.2.2) :: ·)).modify e.2.2
    ((false, e.2.1, e.1) :: ·)) (Array.replicate g.size [])
  -- through a list: the kernel does not reduce `Array.map`
  let sig := (lab.toList.map labSig).toArray
  { lab, par, adj, st := (List.range g.size).foldl (CG.status g lab par adj m g.hasAtMost sig) #[] }

/-- Greedily pick a set of pairwise-distinct nodes; start once from each node and keep the largest,
or stop at the first with `enough` nodes. The inequalities go into a hash set first: ≥n makes n(n-1)/2
of them (v0.26) -/
def greedyNeq (g : CG) (ys : List Nat) (enough : Nat := ys.length) (fast : Bool := true) : List Nat :=
  if ys.length < 2 then ys else
  -- The kernel does not reduce hash sets: proofs that run the reasoner use the list, and never
  -- evaluate the unused set. Built here, not inside a branch, so that it is built once
  -- Pairs among ys only, smaller node first, in a table sized once
  let mem : Std.HashSet Nat := ys.foldl (·.insert ·) (Std.HashSet.emptyWithCapacity (2 * ys.length))
  let set : Std.HashSet (Nat × Nat) := g.neq.foldl (init := Std.HashSet.emptyWithCapacity (min g.neq.length (ys.length * ys.length)))
    fun s (a, b) => if mem.contains a && mem.contains b then s.insert (min a b, max a b) else s
  let isNeq (y z : Nat) : Bool := if fast then set.contains (min y z, max y z) else g.isNeq y z
  let one (l : List Nat) := (l.foldl (fun s y => if s.all (isNeq y) then y :: s else s) []).reverse
  ys.foldl (fun best y => if best.length ≥ enough || best.length == ys.length then best else
    let s := one (y :: ys.erase y); if best.length < s.length then s else best) []

/-- Nominal introduction for a named node with a qualifying blockable
predecessor. Implement the cardinality guess as checked binary cuts: choose
≤1 or ≥2, then ≤2 or ≥3, and so on. The positive lower bound is also checked.
An exact bound lets the ordinary ≥ rule generate pairwise distinct root
witnesses. Merge each unclassified neighbor into a compatible root, retaining
the disequality alternative. No fresh name is added to the interpretation. -/
def nnStep (geMax : Nat) (fast : Bool) (g : CG) (v : View) (nbrs : Nat → Role → List Nat) (i : Nat) : Option Act :=
  let named := fun j => g.roots.contains j || v.lab[j]!.any Concept.isNom
  if v.st[i]! != .live || !named i then none else
  v.lab[i]!.findSome? fun
    | .atMost n r c =>
      if n == 0 || v.lab[i]!.any (fun
        | .atMost k s d => k < n && r == s && c == d
        | _ => false) then none else
      let ys := (nbrs i r).filter fun y => v.lab[y]!.contains c
      let roots := greedyNeq g (ys.filter named) n fast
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
        | none => if n > geMax then none else some (.ge i n r c)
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
  (g.neq.filterMap fun p => if p.1 == i then some p.2 else if p.2 == i then some p.1 else none).dedupNat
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
def trueIn (mem : Concept → Bool) (L : List Concept) : Concept → Bool
  | .or a b => trueIn mem L a || trueIn mem L b || mem (.or a b)
  | .and a b => (trueIn mem L a && trueIn mem L b) || mem (.and a b)
  | .atLeast n r c => L.any fun | .atLeast m r' c' => n ≤ m && r' == r && c' == c | _ => false
  | .atMost n r c => L.any fun | .atMost m r' c' => m ≤ n && r' == r && c' == c | _ => false
  | c => mem c

/-- ¬c follows from the label L by propositional rules alone -/
def falseIn (ex : Concept → Bool) (mem : Concept → Bool) (L : List Concept) : Concept → Bool
  | .or a b => falseIn ex mem L a && falseIn ex mem L b
  | .and a b => falseIn ex mem L a || falseIn ex mem L b
  | .neg c => mem c
  | .bot => true
  | .atLeast n r c => (n == 1 && mem (nnf (∼(.atLeast 1 r c)))) ||
    L.any fun | .atMost m r' c' => m < n && r' == r && c' == c | _ => false
  | .atMost n r c => (n == 0 && mem (nnf (∼(.atMost 0 r c)))) ||
    L.any fun | .atLeast m r' c' => n < m && r' == r && c' == c | _ => false
  | c => ex c || mem (nnf (∼c))

/-- Tables computed once per knowledge base for the rule finder (v0.7): role closures, the
transitive roles, and the absorbed TBox grouped by trigger. Only the rule finder uses them; `exec`
still checks every step from the knowledge base itself. -/
structure FCtx where
  rt : List (Role × List Role × List Role)
  tall : List Role
  /-- `rt` in buckets by the hash of the role (v0.21), or empty -/
  rtab : Array (List (Role × List Role × List Role)) := #[]
  /-- Absorbed domains in rule order for each edge direction. -/
  domains : Array (List (Role × List (Role × Concept) × List (Role × Concept))) := #[]
  /-- Transitive superroles in tall order for each edge direction. -/
  ttab : Array (List (Role × List Role × List Role)) := #[]
  /-- What ∃r.C at a node adds through domains: (r, (s, e)) (v0.24), in buckets by the hash of r -/
  dtab : Array (List (Role × Role × Concept)) := #[]
  lz : List (Concept × List Concept)
  /-- `lz` in buckets by `Concept.key` (v0.20). Empty for proofs in the kernel -/
  tab : Array (List (Concept × List Concept)) := #[]
  /-- The pairs (a, b) with an inclusion {a} ⊑ ¬{b}, in buckets by `pairKey` -/
  apart : Array (List (String × String)) := #[]
  /-- Speculative subset blocking during classification (v0.72). -/
  foldInv : Bool := false
  /-- Try the side of a disjunction that needs no new successors first (v0.18) -/
  easy : Bool := true
  /-- Remember scans without a result (v0.19). Proofs that run the reasoner in the kernel turn this off:
  the kernel reduces the bookkeeping slowly. The actions are the same. -/
  memo : Bool := true
  /-- The largest ≥n expanded into n successors (v0.26) -/
  geMax : Nat := 255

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
  let tall := transAll R
  { rt := rt
    rtab := if !fast then #[] else
      rt.foldl (fun q e => q.modify (slot e.1.hash q.size) (e :: ·)) (Array.replicate (rt.length + 1) [])
    tall
    ttab := if !fast || tall.isEmpty then #[] else
      rt.foldl (fun q (r, f, b) => q.modify (slot r.hash q.size)
        ((r, tall.filter f.contains, tall.filter b.contains) :: ·)) (Array.replicate (rt.length + 1) [])
    domains := if !fast || T.dom.isEmpty then #[] else
      rt.foldl (fun q (r, f, b) => q.modify (slot r.hash q.size)
        ((r, T.dom.filter (f.contains ·.1), T.dom.filter (b.contains ·.1)) :: ·)) (Array.replicate (rt.length + 1) [])
    dtab := if !fast || T.dom.isEmpty then #[] else
      (rt.flatMap fun (r, up, _) => (T.dom.filter fun p => up.contains p.1).map (r, ·)).foldl
        (fun q e => q.modify (slot e.1.hash q.size) (e :: ·)) (Array.replicate (rt.length + 1) [])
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


/-- A hash of a data value, for the index of the value merge rule (v0.54) -/
def Value.hashKey : Value → UInt64
  | .num q => mixHash 1 (mixHash (hash q.num) (hash q.den))
  | .disc s k => mixHash 2 (mixHash (hash s) (hash k))
  | .text s l => mixHash 3 (mixHash (hash s) (hash l))
  | .time q z => mixHash 4 (mixHash (hash q.num) (mixHash (hash q.den)
      (match z with | .none => 0 | .offset m => hash m)))

/-- Add the nominals and data values among some facts to the indexes of the merge rules -/
def addNomVal (fs : List (Nat × Concept)) (m : Std.HashMap String (List Nat) × Std.HashMap UInt64 (List Nat)) :
    Std.HashMap String (List Nat) × Std.HashMap UInt64 (List Nat) :=
  fs.foldl (fun (a, b) f => match f.2 with
    | .nom o => (a.insert o (f.1 :: a.getD o []), b)
    | .data (.value x) => let k := x.hashKey; (a, b.insert k (f.1 :: b.getD k []))
    | _ => (a, b)) m

/-- What the finder remembers between steps (v0.19).
Each scan keeps the awake nodes still to inspect in ascending order. A local
change reinserts the node and, for rules reading adjacent labels, its neighbors.

The view is updated instead of rebuilt (v0.22). Apart from merges, a step only puts facts and edges
in front of the lists of the graph, so the view needs only those. -/
structure FState where
  last : Act := .done
  size : Nat := 0
  view : View := default
  /-- How many facts and edges the view covers, and those lists (v0.55) -/
  facts : Nat := 0
  edges : Nat := 0
  fl : List (Nat × Concept) := []
  el : List (Nat × Role × Nat) := []
  /-- Is there a ≤, a data literal, or a nominal at two nodes? -/
  pw : Bool := false
  hasData : Bool := false
  twice : Bool := false
  clash : Std.TreeSet Nat := {}
  data : Std.TreeSet Nat := {}
  det : Std.TreeSet Nat := {}
  split : Std.TreeSet Nat := {}
  unit : Std.TreeSet Nat := {}
  link : Std.TreeSet Nat := {}
  /-- A satisfied nominal link stays satisfied until a neighbor disappears. -/
  linkC : Array Nat := #[]
  /-- Universal restrictions in label order, including those added by transitivity. -/
  univ : Array (List Concept) := #[]
  expand : Std.TreeSet Nat := {}
  func : Std.TreeSet Nat := {}
  /-- For each node, how many of the first concepts of its label the local deterministic rules
  (⊓, lazy unfolding, Self, domains of ∃ and ≥) have nothing left to do for (v0.53). Labels and edges
  only grow until a merge, which only copies facts and edges or resets the view, so these concepts stay done -/
  locC : Array Nat := #[]
  /-- The label of each node as a hash set, kept with the view when memoizing (v0.53) -/
  labS : Array (Std.HashSet Concept) := #[]
  /-- `labSig` of each label, kept with the view -/
  sig : Array UInt64 := #[]
  /-- The nodes with each nominal, and with each data value by `Value.hashKey`, in any order and
  possibly gone, kept with the view when memoizing (v0.54) -/
  nomAt : Std.HashMap String (List Nat) := {}
  valAt : Std.HashMap UInt64 (List Nat) := {}
  /-- The nodes that take part (v0.24). The nodes of the nominals sleep until an edge joins them to the
  tested concept, or until nothing else is left to do -/
  awake : Array Bool := #[]
  active : List Nat := []
  paths : Std.TreeSet Nat := {}
  disj : Std.TreeSet Nat := {}
  limited : Array Bool := #[]
  nn : Std.TreeSet Nat := {}
  le : Std.TreeSet Nat := {}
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
  | .nomLink i _ j _ => some [i, j]
  -- Forced merges prepend copies and retire b. A branching merge can
  -- instead assert inequality, so it still takes the full rebuild.
  | .valMerge a b _ | .nomMerge a b _ => some [a, b]
  | _ => none

/-- Does a nominal occur at two nodes that are not gone? One pass over the facts -/
def CG.nomTwice (g : CG) (v : View) : Bool :=
  let ns := g.facts.filterMap fun
    | (i, .nom o) => if v.st[i]! != .gone then some (o, i) else none
    | _ => none
  if ns.isEmpty then false else
  let n := ns.length + 1
  (ns.foldl (fun (q : Array (List (String × Nat)) × Bool) (o, i) =>
    let (a, found) := q
    let k := slot o.hash n
    if found then (a, found) else
    -- Look before inserting, so that `a` is not shared when it is modified
    let hit := a[k]!.any fun p => p.1 == o && p.2 != i
    (a.modify k ((o, i) :: ·), hit)) (Array.replicate n [], false)).2

/-- Bring the view and the marks up to date with the graph -/
def FState.refresh (s : FState) (g : CG) (m : Blocking) (R : RBox) : FState :=
  -- Counting the facts of a large graph at every step is slow
  let (nf, ne) := match s.last with
    | .add .. | .br .. | .brR .. | .choose .. => (s.facts + 1, s.edges)
    | _ =>
      -- Steps that touch a few nodes only put entries in front of the lists: count those (v0.55)
      if s.size == 0 || (s.touched g.size).isNone then (g.facts.length, g.edges.length)
      else (s.facts + (newPrefix g.facts s.fl).length, s.edges + (newPrefix g.edges s.el).length)
  let isData := fun (f : Nat × Concept) => match f.2 with | .data _ => true | _ => false
  let bound : Concept → Bool := fun | .atMost .. => true | _ => false
  let universal : Concept → Bool := fun | .all .. => true | _ => false
  match s.touched g.size with
  | none =>
    let no := Array.replicate g.size false
    let v := g.view m
    let awake := if s.size == 0 then no.setIfInBounds 0 true else
      let q := s.awake ++ Array.replicate (g.size - s.awake.size) true
      match s.last with
      | .merge a b | .nomMerge a b _ | .valMerge a b _ => if q[a]! || q[b]! then q.setIfInBounds a true else q
      | _ => q
    let active := (List.range g.size).filter (awake[·]!)
    let todo := Std.TreeSet.ofList active
    { hot := s.hot, awake, active, paths := todo, disj := todo, nn := todo, le := todo, size := g.size, view := v, facts := nf, edges := ne, fl := g.facts, el := g.edges
      limited := v.lab.map (·.any bound)
      pw := g.hasAtMost
      hasData := g.facts.any isData, twice := g.nomTwice v, locC := Array.replicate g.size 0
      linkC := Array.replicate g.size 0, expand := todo
      univ := v.lab.map (·.filter universal)
      labS := v.lab.map Std.HashSet.ofList, sig := v.lab.map labSig
      nomAt := (addNomVal (v.lab.zipIdx.foldl (fun l (L, j) => L.foldl (fun l c => (j, c) :: l) l) []) ({}, {})).1
      valAt := (addNomVal (v.lab.zipIdx.foldl (fun l (L, j) => L.foldl (fun l c => (j, c) :: l) l) []) ({}, {})).2
      clash := todo, data := todo, det := todo, split := todo, unit := todo, link := todo, func := todo }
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
    let all := m.chains || pw != s.pw
    -- Build the sets here. Returning a predicate from a helper can move
    -- the construction under the final node argument in compiled code.
    let dead := if all then Std.HashSet.ofList g.dead else {}
    let roots := if all then Std.HashSet.ofList g.roots else {}
    let merged := match s.last with
      | .valMerge a b _ | .nomMerge a b _ => some (a, b)
      | _ => none
    let flat := g.tree.isEmpty && more == 0 && merged.isNone
    let below := if flat then #[] else (List.range g.size).foldl (fun (a : Array Bool) j =>
      a.push (l.contains j || match par[j]! with | some p => a[p]! | none => false)) #[]
    let sig := fs.foldl (fun a f => a.modify f.1 (· ||| conceptBit f.2)) (s.sig ++ Array.replicate more 0)
    let st := if flat then old.st else (List.range g.size).foldl (fun (st, ch) j =>
      let full := fun (_ : Unit) => g.statusAt lab par adj m pw sig st j
        (if all then dead.contains j else g.dead.contains j)
        (if all then roots.contains j else g.roots.contains j)
      let t := if all || j ≥ s.size || below[j]! then full () else
        if !m.sub then old.st[j]! else
        -- Without inverse roles any earlier node can block j. Only the nodes in `ch`, which changed, can
        -- block it since this step, and the old blocker can have stopped to
        let first := fun k => (ch.filter (· < k)).foldl (fun q w =>
          if q.all (w < ·) && blocks sig lab st w j then some w else q) none
        let up := match par[j]! with | some p => st[p]! == .live | none => true
        if !up then .gone else match old.st[j]! with
        | .live => if g.roots.contains j || par[j]!.isNone || lab[j]!.any Concept.isNom then .live else
          (first j).elim .live .blocked
        | .blocked w => if st[w]! == .live then .blocked ((first w).getD w) else full ()
        | .gone => full ()
      (st.push t, if j ≥ s.size || l.contains j || old.st[j]! != t then j :: ch else ch)) (#[], []) |>.1
    let v : View := { lab, par, adj, st }
    -- A node can also appear or disappear for the rules because blocking changed
    let moved := if flat then [] else (List.range g.size).filter fun i => old.st[i]?.getD .gone != st[i]!
    let dirty := l ++ moved
    let near := dirty.flatMap fun i => i :: adj[i]!.map (·.2.2)
    let awake := match merged with
      | some (a, b) => if s.awake[b]! then s.awake.setIfInBounds a true else s.awake
      | none => es.foldr (fun e q => if q[e.1]! || q[e.2.2]! then (q.setIfInBounds e.1 true).setIfInBounds e.2.2 true else q)
        (s.awake ++ Array.replicate more true)
    let nv := addNomVal fs (s.nomAt, s.valAt)
    let active := if more == 0 && es.isEmpty && merged.isNone then s.active else (List.range g.size).filter (awake[·]!)
    let reset := fun (q : Std.TreeSet Nat) (xs : List Nat) =>
      xs.foldl (fun q i => if awake[i]! then q.insert i else q) q
    -- Only ≤ reads neighboring labels in the clash and number rules.
    let limited := fs.foldl (fun a f => if bound f.2 then a.setIfInBounds f.1 true else a)
      (s.limited ++ Array.replicate more false)
    let counts := if pw then near.filter (limited[·]!) else []
    -- Old edges can propagate a new ∀. Other local additions leave the
    -- deterministic obligations of all neighboring nodes unchanged.
    let det := if !es.isEmpty || !moved.isEmpty || fs.any (universal ·.2) then near else dirty
    -- A new path of length two starts at an endpoint of a new edge or
    -- one hop away. Longer chains and visibility changes use all starts.
    let edgeChange := !es.isEmpty || !moved.isEmpty
    let paths := if R.chains.isEmpty || !edgeChange then s.paths else
      if moved.any (· < s.size) || R.chains.any (fun p => p.1.length > 2) then Std.TreeSet.ofList active
      else reset s.paths near
    let disj := if R.disj.isEmpty || !edgeChange then s.disj else reset s.disj near
    { hot := s.hot, awake, active, paths, disj, limited, nn := reset s.nn counts, le := reset s.le counts, size := g.size, view := v, facts := nf, edges := ne, pw, fl := g.facts, el := g.edges
      locC := s.locC ++ Array.replicate (g.size - s.locC.size) 0
      labS := fs.foldl (fun a f => a.modify f.1 (·.insert f.2)) (s.labS ++ Array.replicate more {})
      univ := fs.foldr (fun f a => if universal f.2 then a.modify f.1 (· ++ [f.2]) else a)
        (s.univ ++ Array.replicate more [])
      linkC := if moved.isEmpty then s.linkC ++ Array.replicate more 0 else Array.replicate g.size 0
      expand := reset s.expand near
      sig, nomAt := nv.1, valAt := nv.2
      hasData := s.hasData || fs.any isData
      -- From the index: a nominal with two nodes that are not gone (v0.55)
      twice := if s.twice || !moved.isEmpty || fs.any (·.2.isNom) then
        nv.1.fold (fun b _ l => b || ((l.filter (st[·]! != .gone)).dedupNat.length ≥ 2)) false else false
      clash := reset s.clash (dirty ++ counts), data := reset s.data dirty
      det := reset s.det det, split := reset s.split dirty
      unit := reset s.unit dirty
      link := reset s.link near, func := reset s.func counts }

/-- Keep the successful node pending. Its next rule may already be enabled. -/
def scan (memo : Bool) (live : Nat → Bool) (nodes : List Nat) (q : Std.TreeSet Nat)
    (f : Nat → Option Act) : Option Act × Std.TreeSet Nat := Id.run do
  if !memo then return (nodes.findSome? fun i => if live i then f i else none, q)
  let mut rest := q
  for i in q do
    if live i then
      if let some a := f i then return (some a, rest)
    rest := rest.erase i
  return (none, rest)

/-- As above, also advancing a cursor per node. -/
def scanC (memo : Bool) (live : Nat → Bool) (nodes : List Nat) (q : Std.TreeSet Nat) (c : Array Nat)
    (f : Nat → Option Act × Nat) : Option Act × Std.TreeSet Nat × Array Nat := Id.run do
  if !memo then return (nodes.findSome? fun i => if live i then (f i).1 else none, q, c)
  let mut rest := q
  let mut cur := c
  for i in q do
    if live i then
      let (a, k) := f i
      cur := cur.setIfInBounds i k
      if a.isSome then return (a, rest, cur)
    rest := rest.erase i
  return (none, rest, cur)

/-- Remember the disjunctions of a conflict, to split them first from now on -/
def FState.note (s : FState) (g : CG) (l : List (Nat × Concept)) : FState :=
  let new := l.filter (·.1 < g.size)
  if new.isEmpty then s else { s with hot := (new ++ s.hot).eraseDups.take 48 }

/-- The first pair of each first component -/
def firstByEnd {α : Type} (l : List (Nat × α)) : List (Nat × α) :=
  (l.foldl (fun (acc : List Nat × List (Nat × α)) p =>
    if acc.1.contains p.1 then acc else (p.1 :: acc.1, p :: acc.2)) ([], [])).2.reverse

/-- Use the same blocking policy for proposal search and graph extraction. -/
def FCtx.blocking (X : FCtx) (K : KB) : Blocking :=
  if X.foldInv then { K.blocking with sub := true } else K.blocking

/-- The next step among the awake nodes -/
def findAwake (K : KB) (T : TB) (X : FCtx) (s : FState) (g : CG) : Act × FState :=
  let m := X.blocking K
  let s := if X.memo then s.refresh g m K.rbox else s
  let v := if X.memo then s.view else g.view m
  let done := fun (a : Act) (s : FState) => (a, { s with last := a })
  let R := K.rbox
  let upF (_ : RBox) (r : Role) : List Role := match X.role r with
    | some p => p.1
    | none => Dali.upF R r
  let upB (_ : RBox) (r : Role) : List Role := match X.role r with
    | some p => p.2
    | none => Dali.upB R r
  let nodes := if X.memo then s.active else List.range g.size
  -- Label membership: the hash sets of the state when memoizing, the lists otherwise
  let mem := fun (i : Nat) (c : Concept) =>
    if X.memo then (s.labS[i]?.map (·.contains c)).getD false else v.lab[i]!.contains c
  let live (i : Nat) : Bool := v.st[i]! != .gone
  let isLive (i : Nat) : Bool := v.st[i]! == .live
  -- ∃r.{o}: an edge to the node of o if there is one, instead of a new node merged into it (v0.38)
  let toNom (i : Nat) (r : Role) (o : String) : Act :=
    let target := if X.memo then ((s.nomAt.getD o []).filter isLive).min?
      else nodes.find? fun j => isLive j && mem j (.nom o)
    match target with
    | some j => .nomLink i r j o
    | none => .new i r (.nom o)
  -- r-neighbors of i (those not discarded)
  let nbrs (i : Nat) (r : Role) : List Nat :=
    (v.adj[i]!.filterMap fun (d, r', y) =>
      if live y && (if d then upF R r' else upB R r').contains r then some y else none).dedupNat
  -- 1. Clashes
  if let some a := g.neq.findSome? fun p => if p.1 == p.2 then some (Act.clashNeq p.1) else none then done a s else
  let (clash, q) := scan X.memo live nodes (q := s.clash) fun i =>
    let L := v.lab[i]!
    let Lm := mem i
    if Lm .bot then some (Act.clashBot i)
    else if let some (a, b) := X.apartIn L then
      if Lm (.neg (.nom b)) then some (Act.clash i (.nom b))
      else some (Act.add i (.neg (.nom b)) (.lazy (.nom a)))
    else
    -- The ∃ of the label with their negations, once per node, in label order (v0.56)
    let exs := L.filterMap fun | .ex r d => some (r, d, nnf (∼d)) | _ => none
    L.findSome? fun
      | .neg a => if Lm a then some (Act.clash i a) else match a with
        | .self r => if (nbrs i r).contains i then some (Act.clashSelf i r) else none
        | _ => none
      | .atMost n r c =>
        let s := greedyNeq g ((nbrs i r).filter fun y => mem y c) (n + 1) X.memo
        if n < s.length then some (Act.clashLe i n r c s)
        else L.findSome? fun
          | .atLeast m r' c' => if n < m && r' == r && c' == c then some (Act.clashNum i m n r c) else none
          | _ => none
      -- Fewer data values than ≥n asks for (v0.26)
      | .atLeast n r c => if n < 2 || (c.dlits).isNone then none else
        let ds := L.filterMap fun | .all r' d => if r' == r && d.dlits.isSome then some d else none | _ => none
        if fewValues n c ds then some (Act.clashFew i n r c ds) else none
      -- ∀r.¬C and ∃r.C exclude each other, even before the successor exists (v0.24)
      | .all r c => (exs.find? fun (r', d, nd) => r' == r && (if c matches .neg _ then c == .neg d else c == nd)).map
          fun (r', d, _) => Act.clash i (.ex r' d)
      | _ => none
  let s := { s with clash := q }
  if let some a := clash then done a s else
  let (clash, q) := if R.disj.isEmpty then (none, s.disj) else scan X.memo live nodes s.disj fun i =>
    R.disj.findSome? fun (r, s) =>
      let ys := nbrs i s
      ((nbrs i r).find? ys.contains).map fun j => Act.clashDisj i j r s
  let s := { s with disj := q }
  let hasData := if X.memo then s.hasData else g.facts.any fun | (_, .data _) => true | _ => false
  if let some a := clash then done a s else
  let (clash, q) := if !hasData then (none, s.data) else scan X.memo live nodes (q := s.data) fun i =>
    let ds := dataLits v.lab[i]!
    if !ds.isEmpty && refute ds then some (Act.clashData i ds) else none
  let s := { s with data := q }
  if let some a := clash then done a s else
  -- 2. Merge nodes carrying the same nominal
  let twice := !X.memo || s.twice
  -- With memoization the nodes of each nominal and of each data value come from indexes that `refresh`
  -- keeps (v0.51 to v0.54): only entries with two live nodes are looked at, and the pair is the one the
  -- list version finds: the first awake node i, the first nominal or value of its label shared with
  -- another node j, and the first such j. The kernel does not reduce hash maps: proofs that run the
  -- reasoner take the list version
  let isAwake := fun j => s.awake[j]?.getD false
  let noms := if !twice then none else if X.memo then
      let dup := s.nomAt.fold (fun (acc : List (String × List Nat)) o l =>
        let ls := (l.filter live).dedupNat
        if ls.length < 2 then acc else (o, ls) :: acc) []
      let cands := (dup.flatMap fun p => p.2.filter isAwake).dedupNat
      match cands.min? with
      | none => none
      | some i => v.lab[i]!.findSome? fun
        | .nom o => (dup.lookup o).bind fun ls =>
            ((ls.filter (· != i)).min?).map fun j => Act.nomMerge (min i j) (max i j) o
        | _ => none
    else nodes.findSome? fun i =>
      if !live i then none else
      v.lab[i]!.findSome? fun
        | .nom o => (nodes.filter fun j => i != j && live j).findSome? fun j =>
            if mem j (.nom o) then some (Act.nomMerge (min i j) (max i j) o) else none
        | _ => none
  let noms := noms <|> if !hasData then none else if X.memo then
      -- Groups by a hash of the value; the value itself is compared below
      let groups := s.valAt.fold (fun (acc : List (UInt64 × List Nat)) k l =>
        let ls := (l.filter fun j => live j && isAwake j).dedupNat
        if ls.length < 2 then acc else (k, ls) :: acc) []
      let cands := ((groups.flatMap (·.2)).dedupNat).mergeSort (· ≤ ·)
      cands.findSome? fun i => v.lab[i]!.findSome? fun
        | .data (.value x) => (groups.lookup x.hashKey).bind fun ls =>
            ((ls.filter fun j => i < j && mem j (.data (.value x))).min?).map fun j => Act.valMerge i j x
        | _ => none
    else nodes.findSome? fun i =>
      if !live i then none else v.lab[i]!.findSome? fun
        | .data (.value x) => (nodes.find? fun j => i < j && live j && mem j (.data (.value x))).map
            fun j => Act.valMerge i j x
        | _ => none
  -- 3. Non-branching rules
  if let some a := noms then done a s else
  let (det, q, locC) := scanC X.memo live nodes (q := s.det) s.locC fun i =>
    let L := v.lab[i]!
    let Lm := mem i
    let asked := fun r e => if X.dtab.isEmpty || !X.memo then none else
      X.dtab[slot r.hash X.dtab.size]!.findSome? fun (r', s, d) =>
        if r' == r && !Lm d then some (Act.add i d (.domE e s)) else none
    let cur := if X.memo then s.locC[i]?.getD 0 else 0
    let locAt : Concept → Option Act := fun
      | .and a b =>
        if !Lm a then some (Act.add i a (.andL b))
        else if !Lm b then some (Act.add i b (.andR a)) else none
      | .self r => if (nbrs i r).contains i then
          (X.lazy (.self r)).findSome? fun e =>
            if Lm e then none else some (Act.add i e (.lazy (.self r)))
        else some (Act.selfEdge i r)
      | .ex r c => asked r (.ex r c)
      | .atLeast (n+1) r c => asked r (.atLeast (n+1) r c)
      | c => (X.lazy c).findSome? fun e =>
          if Lm e then none else some (Act.add i e (.lazy c))
    -- The first concept from the cursor on with something to do; those before it are done
    let rest := L.drop cur
    let found := (rest.zipIdx).findSome? fun (c, k) => (locAt c).map (·, k)
    let loc := found.map (·.1)
    let cur' := cur + (found.map (·.2)).getD rest.length
    if loc.isSome then (loc, cur') else
    let alls := v.adj[i]!.findSome? fun (d, r, j) =>
      if !live j then none else
      let us := if X.memo then s.univ[j]! else v.lab[j]!
      if us.isEmpty then none else
      let up := if d then upB R r else upF R r
      let ts := if X.ttab.isEmpty then X.tall.filter up.contains else
        match X.ttab[slot r.hash X.ttab.size]!.lookup r with
        | some p => if d then p.2 else p.1
        | none => X.tall.filter up.contains  -- query-only role
      us.findSome? fun
        | .all s e =>
          if up.contains s && !Lm e then
            some (Act.add i e (if d then .allB j r s else .allF j r s))
          else ts.findSome? fun t =>
            if (upF R t).contains s && !Lm (.all t e) then
              some (Act.add i (.all t e) (if d then .transB j r t s e else .transF j r t s e))
            else none
        | _ => none
    -- Domain absorption (v0.6): i has an r-neighbor y
    let doms := if alls.isSome || T.dom.isEmpty then none else v.adj[i]!.findSome? fun (d, r', y) =>
      if !live y then none else
      let applicable := if X.domains.isEmpty then none else X.domains[slot r'.hash X.domains.size]!.lookup r'
      let ds := match applicable with
        | some p => if d then p.1 else p.2
        | none => T.dom.filter fun p => (if d then upF R r' else upB R r').contains p.1
      ds.findSome? fun (s, e) => if !Lm e then some (Act.add i e (.dom y s)) else none
    (alls <|> doms, cur')
  let s := { s with det := q, locC }
  if let some a := det then done a s else
  -- 3. Role chains (v0.13): add the implied edges. Transitive roles count as chains t ∘ t ⊑ t
  -- here, because their implied edges can be part of a longer path.
  -- One path per end point, the first in order: a later path to the same node extends to the same ends,
  -- so the first path with a missing edge is unchanged (v0.60)
  let paths : List Role → Nat → List (Nat × List Nat) := fun rs i => rs.foldl (fun front r =>
    firstByEnd (front.flatMap fun p => (nbrs p.1 r).map fun y => (y, y :: p.2))) [(i, [])]
  let chs := if R.chains.isEmpty || (X.memo && s.paths.isEmpty) then none else
    let starts := if X.memo then s.paths.toList else nodes
    (R.chains ++ X.tall.map fun t => ([t, t], t)).findSome? fun (rs, t) => starts.findSome? fun i =>
      if !live i then none else
      match paths rs i with
      | [] => none
      | ps =>
        let have_t := nbrs i t
        ps.findSome? fun p =>
          if have_t.contains p.1 then none else some (Act.chain i rs t p.2.reverse)
  if let some a := chs then done a s else
  let s := { s with paths := {} }
  -- Two r-neighbors in C at a node with ≤1 r.C are the same element: the other branch closes at once,
  -- so this does not wait for the disjunctions (v0.24)
  let (func, q) := if X.memo && !s.pw then (none, s.func) else scan X.memo live nodes (q := s.func) fun i =>
    v.lab[i]!.findSome? fun
      | .atMost 1 r c =>
        match (nbrs i r).filter fun y => mem y c with
        | a :: b :: _ => if g.isNeq a b then none else some (Act.merge (min a b) (max a b))
        | _ => none
      | _ => none
  let s := { s with func := q }
  if let some a := func then done a s else
  -- Try the side without new successors first
  let split := fun i a b => if X.easy && a.generates && !b.generates then Act.brR i a b else Act.br i a b
  -- 4. ⊔: first the disjunctions with a false side (v0.18), which leave no real choice
  let (ors, q) := scan X.memo live nodes (q := s.unit) fun i =>
    let L := v.lab[i]!
    let Lm := mem i
    L.findSome? fun
      | .or a b => if (falseIn (X.excludes L) Lm L a || falseIn (X.excludes L) Lm L b) && !(trueIn Lm L a || trueIn Lm L b) then some (split i a b) else none
      | _ => none
  let s := { s with unit := q }
  if let some a := ors then done a s else
  -- Then the disjunctions of recent conflicts
  let ors := s.hot.findSome? fun (i, c) =>
    if !live i || (X.memo && !s.split.contains i) then none else
    let L := v.lab[i]!
    let Lm := mem i
    match c with
    | .or a b => if Lm c && !(trueIn Lm L a || trueIn Lm L b) then some (split i a b) else none
    | _ => none
  if let some a := ors then done a s else
  -- ∃r.{o} leads to the node of o, which exists already (v0.23). It makes no choice and the graph
  -- does not grow, so it comes before the open disjunctions.
  -- Only after a conflict: many questions need none of these steps
  let (link, q, linkC) := if !X.memo || s.hot.isEmpty then (none, s.link, s.linkC) else
    scanC true isLive nodes s.link s.linkC fun i =>
      let cur := s.linkC[i]!
      let rest := v.lab[i]!.drop cur
      let found := rest.zipIdx.findSome? fun
        | (.ex r (.nom o), k) =>
          if (nbrs i r).any (fun j => mem j (.nom o)) then none else some (toNom i r o, k)
        | _ => none
      (found.map (·.1), cur + (found.map (·.2)).getD rest.length)
  let s := { s with link := q, linkC }
  if let some a := link then done a s else
  let (ors, q) := scan X.memo live nodes (q := s.split) fun i =>
    let L := v.lab[i]!
    let Lm := mem i
    L.findSome? fun
      | .or a b => if trueIn Lm L a || trueIn Lm L b then none else some (split i a b)
      | _ => none
  let s := { s with split := q }
  if let some a := ors then done a s else
  -- 5. ≤: first choose, then merge
  let (nn, q) := if X.memo && !s.pw then (none, s.nn) else
    scan X.memo isLive nodes s.nn (nnStep X.geMax X.memo g v nbrs)
  let s := { s with nn := q }
  if let some a := nn then done a s else
  if let some a := (if hasData then dataStep K g v nbrs nodes else none) then done a s else
  let (les, q) := if X.memo && !s.pw then (none, s.le) else scan X.memo live nodes s.le fun i =>
    v.lab[i]!.findSome? fun
      | .atMost n r c =>
        let ns := nbrs i r
        (ns.findSome? fun y =>
          if mem y c || mem y (nnf (∼c)) || X.excludes v.lab[y]! c then none
          else some (Act.choose y c)) <|>
        (let ys := ns.filter fun y => mem y c
         if n < ys.length then
           ys.findSome? fun a => ys.findSome? fun b =>
             if a < b && !g.isNeq a b then some (Act.merge a b) else none
         else none)
      | _ => none
  let s := { s with le := q }
  if let some a := les then done a s else
  -- 6. ∃ and ≥: only on unblocked nodes; do not create successors if suitable neighbors already exist
  let (exs, q) := scan X.memo isLive nodes s.expand fun i =>
    v.lab[i]!.findSome? fun
      -- A neighbor where c is true by its label alone will do, e.g. one with A for ∃r.(A ⊔ B) (v0.35)
      | .ex r c => if (nbrs i r).any (fun y => c == .top || trueIn (mem y) v.lab[y]! c) then none else
        some (match c with | .nom o => toNom i r o | _ => Act.new i r c)
      | .atLeast n r c =>
        -- n(n-1)/2 inequalities: beyond `geMax` the answer is left open (a model check fails).
        -- Successors that ∀r.D makes data values are cheap to build; up to 4,097 (v0.27)
        let data := v.lab[i]!.any fun
          | .all r' d => r' == r && (match d.dlits with | some ls => ls.any (·.1) | none => false)
          | _ => false
        if n > (if data then max X.geMax 4097 else X.geMax) || n ≤ (greedyNeq g ((nbrs i r).filter fun y => mem y c) n X.memo).length then none
        else some (Act.ge i n r c)
      | _ => none
  done (exs.getD .done) { s with expand := q }

/-- The next step. When the awake nodes are done, all the others wake up -/
def findStep (K : KB) (T : TB) (X : FCtx) (s : FState) (g : CG) : Act × FState :=
  let (a, s) := findAwake K T X s g
  if X.memo && (a matches .done) && s.awake.contains false then
    findAwake K T X { s with awake := s.awake.map fun _ => true } g
  else (a, s)

/-- c may be in the label of node i: the label sets of the state, which `findStep` has brought up to
the graph; always true without memory, so that kernel proofs do not reach the hash sets (v0.56) -/
def FState.pre (X : FCtx) (s : FState) (i : Nat) (c : Concept) : Bool :=
  if X.memo then (s.labS[i]?.map (·.contains c)).getD false else true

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

def CG.toGraph (g : CG) (m : Blocking := {}) : Graph :=
  let v := g.view m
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
def CG.toGraphCopy (R : RBox) (g : CG) (m : Blocking := {}) : Graph :=
  let v := g.view m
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
      -- The label of w can be larger (v0.24). Copy only the successors that y asks for: others could
      -- bring in domain axioms
      if m.sub then
        let own := g.edges.filterMap fun (p, r, j) => if p == y && j == y then (idx[y]!).map fun a => (a, r, a) else none
        let out := g.edges.filter (·.1 == w)
        own ++ v.lab[y]!.flatMap fun
          | .ex s c | .atLeast _ s c => out.filterMap fun (_, r, j) =>
            if (upF R r).contains s && (c == .top || v.lab[j]!.contains c) then match idx[y]!, idx[j]! with
              | some a, some b => some (a, s, b) | _, _ => none
            else none
          | _ => []
      else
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
def CG.toGraphUnroll (g : CG) (b : Blocking := {}) : Graph :=
  let v := g.view b
  let (rank, m) := v.ranks g.size
  let live := (List.range g.size).filter fun i => v.st[i]! == .live
  if live.length * m > 300 then g.toGraph b else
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

/-! `List.eraseDups` compares every element with every one kept before it. On the lists that grow with
the knowledge base (nominals, absorbed items) that is quadratic: 85 s of preparation for an ontology
with 72,000 names. The compiler uses the versions with a hash set below, each proved equal. -/

section Dedup
variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α]

def dedupHLoop : List α → List α → Std.HashSet α → List α
  | [], bs, _ => bs.reverse
  | a :: as, bs, S => if S.contains a then dedupHLoop as bs S else dedupHLoop as (a :: bs) (S.insert a)

def dedupH (l : List α) : List α := dedupHLoop l [] {}

theorem dedupHLoop_eq : ∀ (l bs : List α) (S : Std.HashSet α),
    (∀ x, S.contains x = bs.contains x) → dedupHLoop l bs S = List.eraseDupsBy.loop (· == ·) l bs
  | [], bs, S, _ => by simp [dedupHLoop, List.eraseDupsBy.loop]
  | a :: as, bs, S, h => by
    simp only [dedupHLoop, List.eraseDupsBy.loop]
    have hc : bs.any (a == ·) = S.contains a := by
      rw [h]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.contains_iff_mem, beq_iff_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hx; exact ⟨a, hx, rfl⟩
    rw [hc]
    cases hS : S.contains a
    · simp only [Bool.false_eq_true, ite_false]
      apply dedupHLoop_eq
      intro x
      rw [Std.HashSet.contains_insert]
      simp only [List.contains_cons]
      rw [h x]; congr 1; exact BEq.comm
    · simp only [ite_true]
      exact dedupHLoop_eq as bs S h

theorem dedupH_eq (l : List α) : dedupH l = l.eraseDups := by
  unfold dedupH List.eraseDups List.eraseDupsBy
  exact dedupHLoop_eq l [] {} (by simp)

end Dedup

def KB.nomsWithFast (K : KB) (c : Concept) : List String :=
  dedupH (c.noms ++ K.defs.flatMap (·.2.noms) ++ K.gcis.flatMap (fun p => p.1.noms ++ p.2.noms))

@[csimp] theorem KB.nomsWith_eq_fast : @KB.nomsWith = @KB.nomsWithFast := by
  funext K c; exact (dedupH_eq _).symm

open Absorb in
def KB.absorbFast (K : KB) : TB :=
  let items := (K.gcis.filter fun p => !p.1.isAtom || isDefAtom K p.1).flatMap fun p =>
    absorbRun K (pick K) absFuel absSplits [nnf p.1, nnfP false p.2]
  { trig := (K.gcis.filter (·.1.isAtom)).map (fun p => (p.1, nnf p.2)) ++
      K.defs.map (fun p => (.atom p.1, nnf p.2)) ++
      K.defs.map (fun p => (.neg (.atom p.1), nnfP false p.2)) ++
      dedupH (items.filterMap fun | .trig t e => some (t, e) | _ => none)
    dom := dedupH (items.filterMap fun | .dom r e => some (r, e) | _ => none)
    gci := dedupH (items.filterMap fun | .gci e => some e | _ => none) }

@[csimp] theorem KB.absorb_eq_fast : @KB.absorb = @KB.absorbFast := by
  funext K; unfold KB.absorbFast; simp only [dedupH_eq]; rfl

/-- The initial graph: node 0 carries the concept being tested, and nodes 1…k are the nominals
that occur (v0.5) -/
def CG.init (K : KB) (T : TB) (c : Concept) : CG :=
  let ns := K.nomsWith c
  { facts := (0, nnf c) :: T.gci.map (0, ·) ++
      (List.range ns.length).flatMap fun i => (i + 1, .nom (ns.getD i "")) :: T.gci.map (i + 1, ·)
    edges := []
    size := ns.length + 1 }

/-- `CG.init` without `ns.getD i`, which walks the list once per nominal -/
def CG.initFast (K : KB) (T : TB) (c : Concept) : CG :=
  let ns := K.nomsWith c
  { facts := (0, nnf c) :: T.gci.map (0, ·) ++
      ns.zipIdx.flatMap fun p => (p.2 + 1, .nom p.1) :: T.gci.map (p.2 + 1, ·)
    edges := []
    size := ns.length + 1 }

theorem zipIdx_eq_range_getD (ns : List String) :
    ns.zipIdx = (List.range ns.length).map fun i => (ns.getD i "", i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h : i < ns.length := by simpa using h1
    simp [List.getD_eq_getElem?_getD, h]

@[csimp] theorem CG.init_eq_fast : @CG.init = @CG.initFast := by
  funext K T c
  simp only [CG.init, CG.initFast, zipIdx_eq_range_getD, List.flatMap_map]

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

/-- `Graph.verdict?` with the axioms read through the index of the knowledge base (v0.45): the compiled
code takes the graph through `Graph.checkIdx`, which `Graph.checkIdx_sound` ties to `Graph.check`, so every
`.sat` it returns is a model accepted by the checker. The kernel keeps the plain definition, which
`decide` proofs can evaluate (it cannot reduce hash maps); the index is not part of what they run. -/
unsafe def Graph.verdictIFast (K : KB) (ix : Graph.RelIdx K) (c : Concept) (g : Graph) : Option (KVerdict K c) :=
  if optOff "index" then g.verdict? K c else
  if hr : 0 < g.n then
    if hc : (g.holds K.rbox c 0 && Graph.checkIdx K ix g) = true then
      some (.sat g 0 (by
        simp only [Bool.and_eq_true] at hc
        exact ⟨_, Graph.check_sound K g (Graph.checkIdx_sound K ix g hc.2), ⟨0, hr⟩,
          (Graph.holds_iff _ _ c ⟨0, hr⟩).1 hc.1⟩))
    else none
  else none

@[implemented_by Graph.verdictIFast]
def Graph.verdictI (K : KB) (_ix : Graph.RelIdx K) (c : Concept) (g : Graph) : Option (KVerdict K c) :=
  g.verdict? K c

/-- Everything that depends only on the knowledge base (v0.20). Callers with many questions about
one knowledge base compute it once -/
structure Prep (K : KB) where
  T : TB
  X : FCtx
  sound : ∀ {I : Interp}, K.Models I → T.Sound I
  /-- The axioms indexed by the name they need (v0.44) -/
  rel : Graph.RelIdx K
  /-- The definitions grouped by the name their right side needs (v0.44) -/
  dix : DefIdx

def KB.prep (K : KB) (memo : Bool := true) : Prep K :=
  let T := K.absorb
  if memo then { T := T.index, X := FCtx.make K T true, sound := fun h => TB.index_sound (KB.absorb_sound h), rel := Graph.RelIdx.make K, dix := DefIdx.make K.defs }
  else { T, X := FCtx.make K T, sound := KB.absorb_sound, rel := Graph.RelIdx.make K, dix := DefIdx.make K.defs }

/-- One search; `retry` answers if the search ends with a graph that gives no model -/
def isSatWith (K : KB) (c : Concept) (fuel : Nat) (P : Prep K) (memo easy : Bool) (retry : Unit → KVerdict K c)
    (geMax : Nat := 255) : KVerdict K c :=
  let T := P.T
  let X := { P.X.withRoles K.rbox c with easy, memo, geMax }
  match h : runLearn K T (findStep K T X) {} fuel (CG.init K T c) memo FState.note (FState.pre X) X.memo with
  | .unsat => .unsat fun ⟨_, hI, _, hc⟩ =>
    runLearn_sound hI (P.sound hI) (findStep K T X) {} _ _ _ _ _ _ h (CG.init_inv hI (P.sound hI) hc)
  | .sat t =>
    let fin (g0 : Graph) := fixDefsI K.rbox K.defs P.dix (K.defs.length + 1)
      (transClose K.rbox ((g0.n + 1) * (K.rbox.chains.length + 1)) g0.joinVals)
    let m := X.blocking K
    match (fin (t.toGraph m)).verdictI K P.rel c with
    | some v => v
    | none => match (fin (t.toGraphCopy K.rbox m)).verdictI K P.rel c with
      | some v => v
      | none =>
        -- Large and slow to check, and useful only for the v0.14 role axioms
        let third := if K.rbox.disj.isEmpty && !t.facts.any (·.2.usesSelf) then none
          else (fin (t.toGraphUnroll m)).verdictI K P.rel c
        match third with
        | some v => v
        | none => retry ()
  | .unknown => .unknown "out of fuel, or the reasoner proposed an invalid step"

/-- The two orders of the disjuncts can lead to different graphs, so the second is a second chance -/
def isSatI (K : KB) (c : Concept) (fuel : Nat := defaultFuel) (memo : Bool := true) (P : Prep K := K.prep memo)
    (geMax : Nat := 255) : KVerdict K c :=
  isSatWith K c fuel P memo true (geMax := geMax) fun _ => isSatWith K c fuel P memo false (geMax := geMax) fun _ =>
    .unknown "the model built by the reasoner failed the check (a reasoner bug, cyclic definitions, or only infinite models exist)"

/-! ## Pre-model reuse (v0.38)

When the TBox mentions nominals, every test builds the part of the model around the nominals
again: with hundreds of individuals that is most of the work. Konclude keeps a pre-model instead.
Here the finished graph of the consistency test (`KB.premodel`) is the start of later searches: its
nodes move up by one (`CG.shift`), and the tested concept goes to the new node 0. The pre-model holds
choices that the knowledge base does not entail, so only a satisfiable answer is taken from such a
search, and it is a model accepted by `Graph.check` like any other. Otherwise the ordinary search
answers. -/

/-- Every node number moves up by one, leaving node 0 free -/
def CG.shift (g : CG) : CG :=
  { facts := g.facts.map fun (i, c) => (i + 1, c)
    edges := g.edges.map fun (i, r, j) => (i + 1, r, j + 1)
    neq := g.neq.map fun (a, b) => (a + 1, b + 1)
    size := g.size + 1
    tree := g.tree.map fun (a, b) => (a + 1, b + 1)
    dead := g.dead.map (· + 1)
    roots := g.roots.map (· + 1) }

/-- The finished graph of a search for a model of K, if there is one -/
def KB.premodel (K : KB) (fuel : Nat) (P : Prep K) : Option CG :=
  let X := { P.X.withRoles K.rbox .top with easy := true, memo := true }
  match searchLearn K (findStep K P.T X) FState.note (FState.pre X) X.memo fuel {} (CG.init K P.T .top) [] { T := P.T } with
  | (.sat g, _) => some g
  | _ => none

/-- A model with c at a node, searched from the pre-model; `none` when this search finds none -/
def isSatFrom (K : KB) (c : Concept) (fuel : Nat) (P : Prep K) (pre : CG) : Option (KVerdict K c) :=
  let T := P.T
  let X := { P.X.withRoles K.rbox c with easy := true, memo := true }
  let g0 := { pre.shift with facts := ((0, nnf c) :: T.gci.map (0, ·)) ++ pre.shift.facts }
  match searchLearn K (findStep K T X) FState.note (FState.pre X) X.memo fuel {} g0 [] { T } with
  | (.sat t, _) =>
    let fin (g0 : Graph) := fixDefsI K.rbox K.defs P.dix (K.defs.length + 1)
      (transClose K.rbox ((g0.n + 1) * (K.rbox.chains.length + 1)) g0.joinVals)
    let m := X.blocking K
    match (fin (t.toGraph m)).verdictI K P.rel c with
    | some v => some v
    | none => (fin (t.toGraphCopy K.rbox m)).verdictI K P.rel c
  | _ => none

/-- Shift every node by k, to make room for k new nodes 0 … k-1 -/
def CG.shiftBy (k : Nat) (g : CG) : CG :=
  { facts := g.facts.map fun (i, c) => (i + k, c)
    edges := g.edges.map fun (i, r, j) => (i + k, r, j + k)
    neq := g.neq.map fun (a, b) => (a + k, b + k)
    size := g.size + k
    tree := g.tree.map fun (a, b) => (a + k, b + k)
    dead := g.dead.map (· + k)
    roots := g.roots.map (· + k) }

/-- Group satisfiability (v0.48): one search from the pre-model for a graph with cs[i] at the new
node i, for all i at once. Search only: the graph is returned unchecked, and the caller keeps it
only if `CModel.ofI?` checks it, so a group that fails proves nothing and is split. -/
def satGroupFrom (K : KB) (cs : List Concept) (fuel : Nat) (P : Prep K) (pre : CG) : Option Graph :=
  let T := P.T
  let X := cs.foldl (fun X c => X.withRoles K.rbox c) { P.X with easy := true, memo := true }
  let p := pre.shiftBy cs.length
  let new := cs.zipIdx.flatMap fun (c, i) => (i, nnf c) :: T.gci.map (i, ·)
  let g0 := { p with facts := new ++ p.facts }
  match searchLearn K (findStep K T X) FState.note (FState.pre X) X.memo fuel {} g0 [] { T } with
  | (.sat t, _) =>
    let g := t.toGraph (X.blocking K)
    some (fixDefsI K.rbox K.defs P.dix (K.defs.length + 1)
      (transClose K.rbox ((g.n + 1) * (K.rbox.chains.length + 1)) g.joinVals))
  | _ => none

def isSubI (K : KB) (c d : Concept) (fuel : Nat := defaultFuel) (memo : Bool := true) (P : Prep K := K.prep memo) : KSubVerdict K c d :=
  match isSatI K (c ⊓ ∼d) fuel memo P with
  | .unsat h => .yes ((KB.sub_iff K c d).2 h)
  | .sat g root h => .no g root fun hs => (KB.sub_iff K c d).1 hs h
  | .unknown why => .unknown why

end Dali
