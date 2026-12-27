import Dali.Tableau
import Dali.Graph
import Dali.Index
import Dali.Profile

/-!
# A tableau reasoner for SH (v0.2): general TBoxes, blocking, role hierarchies, transitive roles

Four things are added on top of the v0.1 ALC tableau:

1. **General TBoxes**: a GCI C ⊑ D whose left-hand side is not atomic is internalized: nnf(¬C ⊔ D)
   is added to the label of every new node.
2. **Absorption (lazy unfolding)**: GCIs A ⊑ D with an atomic left-hand side and definitions A ≡ C
   are not internalized. Instead, D or C is added only when A enters a label, and nnf(¬C) only when
   ¬A enters a label. This avoids a large number of ⊔-branches; otherwise every definition would
   have to be tried both ways at every node.
3. **Subset blocking**: once a node is saturated, if its label is contained in the label of some
   ancestor, it is not expanded further, and in the model the edge pointing to it is redirected to
   that ancestor. This makes the procedure stop even on cyclic TBoxes.
4. **H and S**: the r-successor created for ∃r.C receives the D of every ∀s.D with s a superrole of
   r (role hierarchy). If r ⊑* t ⊑* s and t is transitive, the successor also receives ∀t.D (the
   ∀⁺ rule, for transitive roles).

The guarantees are obtained as in v0.1, but both directions are now stronger:

- **Unsatisfiable**: `tabK_sound` proves this for all interpretations satisfying the KB. The proof
  uses only the fact that "whatever a rule adds already holds in the model", so optimizations such
  as absorption and blocking cannot break it. Blocking can only make the reasoner say
  "unsatisfiable" less often, never more often.
- **Satisfiable**: the tableau tree is unraveled into a finite graph (blocked nodes are merged into
  their ancestors), the edges for transitive roles are completed, and `Graph.check` then verifies
  that the result is a model of **the whole KB** in which the original concept holds at the root.
  In v0.1, a counter-model w.r.t. a TBox was only a counter-model for the unfolded concepts; now it
  is a genuine model of the KB. So answers of the form "K ⊭ C ⊑ D" carry a proof as well.

Termination and completeness are still not proved; fuel serves as a safeguard.
-/

namespace Dali
open Concept

/-! ## Helper functions for the rules -/

/-- GCIs whose left-hand side is such a concept can be absorbed: an atom A, or a nominal {a} (v0.5; ABox assertions are written as {a} ⊑ C) -/
def Concept.isAtom : Concept → Bool | .atom _ => true | .nom _ => true | _ => false

namespace KB

/-- Internalized GCIs: each C ⊑ D whose left-hand side is neither an atom nor a nominal becomes nnf(¬C ⊔ D), added to every node -/
def tconc (K : KB) : List Concept :=
  (K.gcis.filter fun p => !p.1.isAtom).map fun p => nnf (.or (.neg p.1) p.2)

/-- Absorption: the concepts added when A enters a label, and those added when ¬A enters a label -/
def lazyPos (K : KB) (a : String) : List Concept :=
  ((K.gcis.filter fun p => p.1 == .atom a).map fun p => nnf p.2) ++
  ((K.defs.filter fun p => p.1 == a).map fun p => nnf p.2)

def lazyNeg (K : KB) (a : String) : List Concept :=
  (K.defs.filter fun p => p.1 == a).map fun p => nnfP false p.2

def lazy (K : KB) : Concept → List Concept
  | .atom a => K.lazyPos a
  | .neg (.atom a) => K.lazyNeg a
  | .nom a => (K.gcis.filter fun p => p.1 == .nom a).map fun p => nnf p.2
  | _ => []

/-- Role hierarchy: the successor for ∃r.C receives the D of every ∀s.D with s a superrole of r -/
def allsH (K : KB) (r : Role) (l : List Concept) : List Concept :=
  l.filterMap fun
    | .all s d => if (sups K.rbox r).contains s then some d else none
    | _ => none

/-- ∀⁺: if r ⊑* t ⊑* s and t is transitive, the successor receives ∀t.D -/
def allsT (K : KB) (r : Role) (l : List Concept) : List Concept :=
  l.flatMap fun
    | .all s d => (K.rbox.trans.filter fun t =>
        (sups K.rbox r).contains t && (sups K.rbox t).contains s).map fun t => .all t d
    | _ => []

/-- The initial label of the successor created for ∃r.C -/
def succLabel (K : KB) (done : List Concept) (r : Role) (c : Concept) : List Concept :=
  c :: (K.allsH r done ++ K.allsT r done ++ K.tconc)

end KB

/-! ## tableau -/

/-- The tree produced by the tableau; `back k` is a node blocked by the k-th ancestor (0 is the parent) -/
inductive Tree where
  | node (atoms : List String) (succ : List (Role × Tree))
  | back (k : Nat)
  deriving Repr, Inhabited

inductive Res where
  | unsat
  | sat (t : Tree)
  | unknown
  deriving Repr, Inhabited

def Res.isUnsat : Res → Bool | .unsat => true | _ => false

def collectT : List (Role × Res) → Option (List (Role × Tree))
  | [] => some []
  | (r, .sat t) :: rest => (collectT rest).map ((r, t) :: ·)
  | _ :: _ => none

def combineT (done : List Concept) (ch : List (Role × Res)) : Res :=
  if ch.any (fun p => p.2.isUnsat) then .unsat
  else match collectT ch with
    | some kids => .sat (.node (posAtoms done) kids)
    | none => .unknown

/-- Subset blocking: which ancestor's label contains the label of the current node -/
def blockIdx (done : List Concept) (anc : List (List Concept)) : Option Nat :=
  anc.findIdx? fun a => done.all (a.contains ·)

/-- `tabK K n todo done anc`: `todo` is still to be processed, `done` has been processed (only
literals and ∃/∀ remain), `anc` holds the labels of the ancestor nodes (nearest first), and `n` is
the fuel -/
def tabK (K : KB) : Nat → List Concept → List Concept → List (List Concept) → Res
  | 0, _, _, _ => .unknown
  | n+1, .and c d :: todo, done, anc => tabK K n (c :: d :: todo) done anc
  | n+1, .or c d :: todo, done, anc =>
    if done.contains c || done.contains d then tabK K n todo done anc
    else match tabK K n (c :: todo) done anc with
      | .unsat => tabK K n (d :: todo) done anc
      | r => r
  | n+1, c :: todo, done, anc =>
    if done.contains c then tabK K n todo done anc
    else tabK K n (K.lazy c ++ todo) (c :: done) anc
  | n+1, [], done, anc =>
    if clash done then .unsat
    else match blockIdx done anc with
      | some k => .sat (.back k)
      | none => combineT done ((exsOf done).map fun (r, c) =>
          (r, tabK K n (K.succLabel done r c) [] (done :: anc)))

/-! ## Soundness -/

section Sound
variable {K : KB} {I : Interp}

theorem combineT_unsat {done : List Concept} {ch : List (Role × Res)}
    (h : combineT done ch = .unsat) : ∃ p ∈ ch, p.2 = .unsat := by
  unfold combineT at h
  split at h
  · rename_i hany
    simp only [List.any_eq_true] at hany
    obtain ⟨p, hp, hu⟩ := hany
    refine ⟨p, hp, ?_⟩
    cases h' : p.2 <;> simp_all [Res.isUnsat]
  · split at h <;> simp at h

theorem tconc_sound (hI : K.Models I) (x : I.Δ) : ∀ e ∈ K.tconc, e.sem I x := by
  intro e he
  simp only [KB.tconc, List.mem_map, List.mem_filter] at he
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := he
  rw [nnf_sem]
  by_cases h : p.1.sem I x
  · exact .inr (hI.2.1 p hp x h)
  · exact .inl h

theorem lazy_sound (hI : K.Models I) (x : I.Δ) (c : Concept) (hc : c.sem I x) :
    ∀ e ∈ K.lazy c, e.sem I x := by
  intro e he
  match c, he with
  | .atom a, he =>
    simp only [KB.lazy, KB.lazyPos, List.mem_append, List.mem_map, List.mem_filter,
      beq_iff_eq] at he
    rcases he with ⟨p, ⟨hp, hpa⟩, rfl⟩ | ⟨p, ⟨hp, hpa⟩, rfl⟩
    · rw [nnf_sem]; apply hI.2.1 p hp x; rw [hpa]; exact hc
    · rw [nnf_sem]; exact (hI.1 p hp x).1 (by rw [hpa]; exact hc)
  | .neg (.atom a), he =>
    simp only [KB.lazy, KB.lazyNeg, List.mem_map, List.mem_filter, beq_iff_eq] at he
    obtain ⟨p, ⟨hp, hpa⟩, rfl⟩ := he
    rw [nnfP_sem]; simp only [pol]
    intro h; apply hc; have := (hI.1 p hp x).2 h; rw [hpa] at this; exact this
  | .nom a, he =>
    simp only [KB.lazy, List.mem_map, List.mem_filter, beq_iff_eq] at he
    obtain ⟨p, ⟨hp, hpa⟩, rfl⟩ := he
    rw [nnf_sem]; apply hI.2.1 p hp x; rw [hpa]; exact hc
  | .top, he | .bot, he | .and _ _, he | .or _ _, he | .ex _ _, he | .all _ _, he
  | .neg .top, he | .neg .bot, he | .neg (.neg _), he | .neg (.and _ _), he
  | .neg (.or _ _), he | .neg (.ex _ _), he | .neg (.all _ _), he
  | .atLeast .., he | .atMost .., he | .neg (.atLeast ..), he | .neg (.atMost ..), he
  | .neg (.nom _), he | .self _, he | .neg (.self _), he
  | .data _, he | .neg (.data _), he =>
    simp [KB.lazy] at he

/-- The successor label holds at the successor -/
theorem succLabel_sound (hI : K.Models I) {done : List Concept} {x y : I.Δ} {r : Role} {c : Concept}
    (hx : ∀ e ∈ done, e.sem I x) (hr : I.role r x y) (hc : c.sem I y) :
    ∀ e ∈ K.succLabel done r c, e.sem I y := by
  intro e he
  simp only [KB.succLabel, List.mem_cons, List.mem_append] at he
  rcases he with rfl | (he | he) | he
  · exact hc
  · -- role hierarchy
    simp only [KB.allsH, List.mem_filterMap] at he
    obtain ⟨a, ha, he⟩ := he
    cases a <;> simp at he
    rename_i s d
    obtain ⟨hs, rfl⟩ := he
    exact hx _ ha y (sups_sound hI.2.2.1 hs x y hr)
  · -- ∀⁺
    simp only [KB.allsT, List.mem_flatMap] at he
    obtain ⟨a, ha, he⟩ := he
    cases a <;> simp at he
    rename_i s d
    obtain ⟨t, ⟨ht, hrt, hts⟩, rfl⟩ := he
    intro z hyz
    have hxy : I.role t x y := sups_sound hI.2.2.1 hrt x y hr
    have hxz : I.role t x z := hI.2.2.1.2.1 t ht x y z hxy hyz
    exact hx _ ha z (sups_sound hI.2.2.1 hts x z hxz)
  · exact tconc_sound hI y e he

theorem tabK_sound (hI : K.Models I) : ∀ (n : Nat) (todo done : List Concept) (anc : List (List Concept)),
    tabK K n todo done anc = .unsat → ∀ x : I.Δ, ¬ ∀ e ∈ todo ++ done, e.sem I x := by
  intro n
  induction n with
  | zero => intro todo done anc h; simp [tabK] at h
  | succ n ih =>
    intro todo done anc h x hx
    -- literals, ∃ and ∀ are moved to done (dropped if already in done): satisfiability is unchanged
    have move : ∀ c todo', c.sem I x → (∀ e ∈ todo' ++ done, e.sem I x) →
        (if done.contains c then tabK K n todo' done anc
          else tabK K n (K.lazy c ++ todo') (c :: done) anc) = .unsat → False := by
      intro c todo' hc hrest h
      split at h
      · exact ih _ _ _ h x hrest
      · refine ih _ _ _ h x fun e he => ?_
        simp only [List.mem_append, List.mem_cons] at he
        rcases he with (he | he) | rfl | he
        · exact lazy_sound hI x c hc e he
        · exact hrest e (by simp [he])
        · exact hc
        · exact hrest e (by simp [he])
    cases todo with
    | nil =>
      simp only [tabK] at h
      split at h
      · rename_i hcl; exact clash_sound hcl ⟨I, x, by simpa using hx⟩
      · split at h
        · simp at h
        · obtain ⟨p, hp, hu⟩ := combineT_unsat h
          simp only [List.mem_map] at hp
          obtain ⟨⟨r, c⟩, hrc, rfl⟩ := hp
          obtain ⟨y, hry, hy⟩ := hx (.ex r c) (by simpa using mem_exsOf hrc)
          exact ih _ _ _ hu y fun e he =>
            succLabel_sound hI (fun e he => hx e (by simpa using he)) hry hy e (by simpa using he)
    | cons c todo' =>
      have hc : c.sem I x := hx c (by simp)
      have hrest : ∀ e ∈ todo' ++ done, e.sem I x := fun e he => hx e (by simp [he])
      cases c with
      | and c d =>
        simp only [tabK] at h
        refine ih _ _ _ h x fun e he => ?_
        simp only [List.cons_append, List.mem_cons] at he
        rcases he with rfl | rfl | he
        · exact hc.1
        · exact hc.2
        · exact hrest e he
      | or c d =>
        simp only [tabK] at h
        split at h
        · exact ih _ _ _ h x hrest
        · split at h
          · rename_i hl
            rcases hc with hc | hd
            · exact ih _ _ _ hl x fun e he => by
                simp only [List.cons_append, List.mem_cons] at he
                rcases he with rfl | he
                · exact hc
                · exact hrest e he
            · exact ih _ _ _ h x fun e he => by
                simp only [List.cons_append, List.mem_cons] at he
                rcases he with rfl | he
                · exact hd
                · exact hrest e he
          · rename_i hl; exact hl h
      | top => simp only [tabK] at h; exact move _ _ hc hrest h
      | bot => simp only [tabK] at h; exact move _ _ hc hrest h
      | atom a => simp only [tabK] at h; exact move _ _ hc hrest h
      | neg c => simp only [tabK] at h; exact move _ _ hc hrest h
      | ex r c => simp only [tabK] at h; exact move _ _ hc hrest h
      | all r c => simp only [tabK] at h; exact move _ _ hc hrest h
      | atLeast n r c => simp only [tabK] at h; exact move _ _ hc hrest h
      | atMost n r c => simp only [tabK] at h; exact move _ _ hc hrest h
      | nom a => simp only [tabK] at h; exact move _ _ hc hrest h
      | self r => simp only [tabK] at h; exact move _ _ hc hrest h
      | data a => simp only [tabK] at h; exact move _ _ hc hrest h

end Sound

/-! ## Unraveling the tree into a graph -/

/-- Returns the index of the root node and the new graph. A blocked node does not become a node of its own; its incoming edge goes directly to the blocking ancestor -/
def build : Nat → Tree → List Nat → Graph → Option (Nat × Graph)
  | 0, _, _, _ => none
  | _+1, .back _, _, _ => none
  | n+1, .node atoms succ, path, g =>
    let id := g.labels.size
    let g := { g with labels := g.labels.push atoms }
    (succ.foldlM (init := g) fun (g : Graph) (p : Role × Tree) =>
      match p with
      | (r, t) => match t with
      | .back k => ((id :: path)[k]?).map fun tgt => { g with edges := (id, r, tgt) :: g.edges }
      | t => (build n t (id :: path) g).map fun (q : Nat × Graph) => { q.2 with edges := (id, r, q.1) :: q.2.edges }
    ).map (id, ·)

/-- The nodes at the end of an rs-path from i -/
def Graph.ends (R : RBox) (g : Graph) : List Role → Nat → List Nat
  | [], i => [i]
  | r :: rs, i => ((List.range g.n).filter (g.roleB R r i ·)).flatMap (Graph.ends R g rs) |>.eraseDups

/-- Drop adjacent duplicates: on a sorted list, all duplicates -/
def dedupSorted : List Nat → List Nat
  | a :: b :: l => if a == b then dedupSorted (b :: l) else a :: dedupSorted (b :: l)
  | l => l

/-- Completing edges for transitive roles and role chains (v0.13): if t is transitive and i —t→ j —t→ k, add an edge i —t→ k -/
def transStep (R : RBox) (g : Graph) : Graph :=
  let N := List.range g.n
  -- The table must be a value: a function that contains it would build it again at each call
  let rows := if g.n < 30 then none else some (Graph.adjacency R g)
  let rel := fun i t j => match rows with
    | some rows => Graph.related rows i t j
    | none => g.roleB R t i j
  -- On a large graph only neighbors can be related (v0.47): the rows list them. The lists are built
  -- once per step, sorted and without duplicates (eraseDups is quadratic in the degree)
  let nearT : Option (Array (List Nat)) := rows.map fun rows =>
    Array.ofFn fun (i : Fin g.n) => dedupSorted (((Graph.nbrIds rows i).filter (· < g.n)).mergeSort)
  let near := fun i => match nearT with
    | some t => t.getD i []
    | none => N
  let new := R.trans.flatMap fun t => N.flatMap fun i => (near i).flatMap fun j =>
    if rel i t j then
      (near j).filterMap fun k => if rel j t k && !rel i t k then some (i, t, k) else none
    else []
  -- The ends of an rs-path from i; on a large graph through the rows, as for transitive roles
  let ends := fun (rs : List Role) (i : Nat) => match rows with
    | some _ => rs.foldl (fun xs r => dedupSorted (xs.flatMap fun x => (near x).filter (rel x r ·)).mergeSort) [i]
    | none => g.ends R rs i
  let new := new ++ R.chains.flatMap fun (rs, t) => N.flatMap fun i =>
    (ends rs i).filterMap fun k => if rel i t k then none else some (i, t, k)
  { g with edges := new.eraseDups ++ g.edges }

def transClose (R : RBox) : Nat → Graph → Graph
  | 0, g => g
  | n+1, g =>
    let g' := transStep R g
    if g'.edges.length == g.edges.length then g else transClose R n g'

/-- Recompute the extensions of defined names from their definitions: A belongs to node i iff C holds at i (for acyclic definitions this stabilizes after a few iterations) -/
def fixDefs (R : RBox) (defs : List (String × Concept)) : Nat → Graph → Graph
  | 0, g => g
  | n+1, g =>
    let isDef (a : String) := defs.any (·.1 == a)
    -- On a large graph each definition is evaluated once for all nodes (v0.24)
    let vals : List (String × (Nat → Bool)) :=
      if g.n * defs.length < 1000 then defs.map fun p => (p.1, g.holds R p.2) else
        let rows := Graph.adjacency R g
        let S := Graph.labelSet g
        defs.map fun p =>
          -- A definition whose side holds nowhere adds its name nowhere (v0.29)
          if !Graph.mayHoldS S p.2 then (p.1, fun _ => false)
          else let t := Graph.extensionB g rows p.2; (p.1, t.get)
    let labels := (List.range g.n).map fun i =>
      (g.lab i).filter (!isDef ·) ++ (vals.filter fun p => p.2 i).map (·.1) |>.eraseDups
    if labels.toArray == g.labels then g else fixDefs R defs n { g with labels := labels.toArray }

/-- The definitions of a knowledge base grouped by the name their right side needs (v0.44), with the
position of each in the list, so that the live ones can be put back in their order -/
structure DefIdx where
  ix : Graph.AxIdx (Nat × (String × Concept))
  names : Std.HashSet String

def DefIdx.make (defs : List (String × Concept)) : DefIdx :=
  { ix := Graph.AxIdx.build (fun p => Graph.guardOf p.2.2) ((List.range defs.length).zip defs)
    names := Std.HashSet.ofList (defs.map (·.1)) }

/-- `fixDefs` on a large graph, evaluating only the definitions whose right side may hold somewhere.
Those are taken from the index and sorted into their original order, so the labels come out exactly
as `fixDefs` gives them. Not part of the checker: the graph it returns is checked like any other. -/
def fixDefsI (R : RBox) (defs : List (String × Concept)) (dix : DefIdx) : Nat → Graph → Graph
  | 0, g => g
  | n+1, g =>
    if optOff "index" || g.n * defs.length < 1000 then fixDefs R defs (n+1) g else
    let rows := Graph.adjacency R g
    let S := Graph.labelSet g
    let live := (dix.ix.cands S).filter (fun p => Graph.mayHoldS S p.2.2)
    let live := (live.toArray.qsort fun a b => a.1 < b.1).toList
    let vals := live.map fun p => (p.2.1, (Graph.extensionB g rows p.2.2).get)
    let labels := (List.range g.n).map fun i =>
      (g.lab i).filter (!dix.names.contains ·) ++ (vals.filter fun p => p.2 i).map (·.1) |>.eraseDups
    if labels.toArray == g.labels then g else fixDefsI R defs dix n { g with labels := labels.toArray }

/-! ## Public interface -/

inductive KVerdict (K : KB) (c : Concept) where
  /-- Satisfiable: g is a model of K, and c holds at node root -/
  | sat (g : Graph) (root : Nat) (h : K.Sat c)
  | unsat (h : ¬ K.Sat c)
  | unknown (why : String)

def defaultFuel : Nat := 100000

def isSatK (K : KB) (c : Concept) (fuel : Nat := defaultFuel) : KVerdict K c :=
  match h : tabK K fuel (nnf c :: K.tconc) [] [] with
  | .unsat => .unsat fun ⟨I, hI, x, hc⟩ =>
      tabK_sound hI _ _ _ _ h x fun e he => by
        simp only [List.append_nil, List.mem_cons] at he
        rcases he with rfl | he
        · exact (nnf_sem I c x).2 hc
        · exact tconc_sound hI x e he
  | .sat t =>
    match build fuel t [] { labels := #[], edges := [] } with
    | none => .unknown "the tree built by the reasoner could not be unraveled into a graph (reasoner bug)"
    | some (root, g0) =>
      let g := fixDefs K.rbox K.defs (K.defs.length + 1) (transClose K.rbox (g0.n + 1) g0)
      if hr : root < g.n then
        if hc : (g.holds K.rbox c root && Graph.check K g) = true then
          .sat g root (by
            simp only [Bool.and_eq_true] at hc
            exact ⟨_, Graph.check_sound K g hc.2, ⟨root, hr⟩, (Graph.holds_iff _ _ c ⟨root, hr⟩).1 hc.1⟩)
        else .unknown "the model built by the reasoner failed the check (reasoner bug, or cyclic definitions)"
      else .unknown "the model built by the reasoner has no root node (reasoner bug)"
  | .unknown => .unknown "out of fuel"

inductive KSubVerdict (K : KB) (c d : Concept) where
  | yes (h : K.Sub c d)
  /-- Counterexample: g is a model of K in which node root belongs to c but not to d -/
  | no (g : Graph) (root : Nat) (h : ¬ K.Sub c d)
  | unknown (why : String)

def isSubK (K : KB) (c d : Concept) (fuel : Nat := defaultFuel) : KSubVerdict K c d :=
  match isSatK K (c ⊓ ∼d) fuel with
  | .unsat h => .yes ((KB.sub_iff K c d).2 h)
  | .sat g root h => .no g root fun hs => (KB.sub_iff K c d).1 hs h
  | .unknown why => .unknown why

def KSubVerdict.isYes {K c d} : KSubVerdict K c d → Bool | .yes _ => true | _ => false
def KSubVerdict.isNo {K c d} : KSubVerdict K c d → Bool | .no .. => true | _ => false

theorem KSubVerdict.sound {K c d} (v : KSubVerdict K c d) (h : v.isYes = true) : K.Sub c d := by
  cases v with
  | yes h' => exact h'
  | _ => simp [isYes] at h

theorem KSubVerdict.refute {K c d} (v : KSubVerdict K c d) (h : v.isNo = true) : ¬ K.Sub c d := by
  cases v with
  | no _ _ h' => exact h'
  | _ => simp [isNo] at h

def KVerdict.isUnsat {K c} : KVerdict K c → Bool | .unsat _ => true | _ => false
def KVerdict.isSat {K c} : KVerdict K c → Bool | .sat .. => true | _ => false

theorem KVerdict.sound {K c} (v : KVerdict K c) (h : v.isUnsat = true) : ¬ K.Sat c := by
  cases v with
  | unsat h' => exact h'
  | _ => simp [isUnsat] at h

theorem KVerdict.witness {K c} (v : KVerdict K c) (h : v.isSat = true) : K.Sat c := by
  cases v with
  | sat _ _ h' => exact h'
  | _ => simp [isSat] at h

end Dali
