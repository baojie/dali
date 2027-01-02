import Dali.Define
import Dali.EL
import Dali.Local
import Dali.SHI
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# ABox abstraction: one model for a large ABox from one individual per type

Try one object with a separate node per literal first. If that fails,
individuals with the same asserted concepts and the same kinds of assertions (roles out, roles in,
data properties) are represented by one of them. The search finds a model of this small knowledge
base. In the EL fragment we try assigning the original names to their representatives directly.
Otherwise the model is unfolded again: every individual gets a node with the labels of its
representative and its own assertions (after Glimm, Kazakov, Liebig, Tran and Vialard, "Abstraction
refinement for ontology materialization", ISWC 2014, used here to guess a model instead of deriving
entailments).

Nothing here is proved. The classifier gives the graph to the checker (`Graph.checkLocal`), which
accepts it only if it is a model; a mistake here costs speed, never a wrong answer.
-/

namespace Dali
open Concept

namespace Abstract

/-- The assertions about one individual -/
structure Ind where
  concepts : List Concept := []
  out : List (Role × String) := []
  ins : List Role := []
  data : List (Role × Value) := []

structure ABox where
  inds : Std.HashMap String Ind := {}
  /-- individuals in order of first occurrence -/
  order : Array String := #[]

def ABox.modify (A : ABox) (a : String) (f : Ind → Ind) : ABox :=
  if A.inds.contains a then { A with inds := A.inds.modify a f }
  else { inds := A.inds.insert a (f {}), order := A.order.push a }

/-- Record the assertion {a} ⊑ c -/
def ABox.add (A : ABox) (a : String) : Concept → ABox
  | .and c d => (A.add a c).add a d
  | .ex r (.nom b) | .atLeast 1 r (.nom b) =>
    (A.modify a fun i => { i with out := (r, b) :: i.out }).modify b fun i => { i with ins := r :: i.ins }
  | .ex r (.data (.value v)) | .atLeast 1 r (.data (.value v)) =>
    A.modify a fun i => { i with data := (r, v) :: i.data }
  | c => A.modify a fun i => { i with concepts := c :: i.concepts }

private def sortedSet (l : List String) : List String :=
  (l.foldl (fun (s : Std.HashSet String) x => s.insert x) {}).toList.mergeSort (· ≤ ·)

private def kind : Value → String
  | .num _ => "n" | .disc s _ => "d" ++ s | .text .. => "s" | .time .. => "t"

/-- The key of the type of an individual. An individual named by the TBox is a type of its own. -/
def key (fixed : Std.HashSet String) (a : String) (i : Ind) : String :=
  if fixed.contains a then "!" ++ a else
  "|".intercalate
    [ ";".intercalate (sortedSet (i.concepts.map toString))
    , ";".intercalate (sortedSet (i.out.map (·.1)))
    , ";".intercalate (sortedSet i.ins)
    , ";".intercalate (sortedSet (i.data.map fun p => p.1 ++ ":" ++ kind p.2)) ]

structure Types where
  /-- the number of the type of each individual -/
  of : Std.HashMap String Nat := {}
  /-- the representative of each type -/
  reps : Array String := #[]

def types (A : ABox) (fixed : Std.HashSet String) : Types := Id.run do
  let mut ids : Std.HashMap String Nat := {}
  let mut t : Types := {}
  for a in A.order do
    let k := key fixed a (A.inds.getD a {})
    match ids[k]? with
    | some n => t := { t with of := t.of.insert a n }
    | none =>
      ids := ids.insert k t.reps.size
      t := { of := t.of.insert a t.reps.size, reps := t.reps.push a }
  return t

/-- The knowledge base of the representatives -/
def abstractKB (K : KB) (tbox : List (Concept × Concept)) (A : ABox) (t : Types) : KB := Id.run do
  let mut gcis : List (Concept × Concept) := []
  for a in t.reps do
    let i := A.inds.getD a {}
    for c in i.concepts do gcis := (.nom a, c) :: gcis
    for (r, v) in i.data do gcis := (.nom a, .ex r (.data (.value v))) :: gcis
  let mut seen : Std.HashSet (Nat × String × Nat) := {}
  for a in A.order do
    let x := t.of.getD a 0
    for (r, b) in (A.inds.getD a {}).out do
      let y := t.of.getD b 0
      if !seen.contains (x, r, y) then
        seen := seen.insert (x, r, y)
        gcis := (.nom t.reps[x]!, .ex r (.nom t.reps[y]!)) :: gcis
  return { K with gcis := tbox ++ gcis }

/-- A node for every individual, from the model g of the representatives -/
def unfold (A : ABox) (t : Types) (g : Graph) : Graph := Id.run do
  let noms : Std.HashMap String Nat := g.noms.foldl (fun m p => m.insertIfNew p.1 p.2) {}
  let valued : Std.HashSet Nat := g.vals.foldl (fun s p => s.insert p.1) {}
  let repNode := t.reps.map fun a => noms.getD a 0
  let mut labels := g.labels
  let mut vals := g.vals
  let mut valNode : Std.HashMap String Nat :=
    g.vals.foldl (fun m p => m.insert (DAtom.value p.2).toStr p.1) {}
  let mut node : Std.HashMap String Nat := {}
  for a in A.order do
    let x := t.of.getD a 0
    if t.reps[x]! == a then
      node := node.insert a repNode[x]!
    else
      node := node.insert a labels.size
      labels := labels.push (g.lab repNode[x]!)
  -- the edges of the representatives' model that leave each node, for the copies
  let out : Std.HashMap Nat (List (Role × Nat)) :=
    g.edges.foldl (fun m (i, r, j) => m.insert i ((r, j) :: m.getD i [])) {}
  let mut edges : List (Nat × Role × Nat) := g.edges
  let mut have_ : Std.HashSet (Nat × String × Nat) :=
    g.edges.foldl (fun s (i, r, j) => s.insert (i, r, j)) {}
  for a in A.order do
    let x := t.of.getD a 0
    let m := node.getD a 0
    let mut new : List (Role × Nat) := []
    if t.reps[x]! != a then
      new := (out.getD repNode[x]! []).filter fun p => !valued.contains p.2
    let i := A.inds.getD a {}
    for (r, b) in i.out do new := (r, node.getD b 0) :: new
    for (r, v) in i.data do
      let k := (DAtom.value v).toStr
      let j ← match valNode[k]? with
        | some j => pure j
        | none =>
          let j := labels.size
          labels := labels.push []
          vals := (j, v) :: vals
          valNode := valNode.insert k j
          pure j
      new := (r, j) :: new
    for (r, j) in new do
      if !have_.contains (m, r, j) then
        have_ := have_.insert (m, r, j)
        edges := (m, r, j) :: edges
  let extra := g.noms.filter fun p => !node.contains p.1
  return { labels, edges, noms := A.order.toList.map (fun a => (a, node.getD a 0)) ++ extra, vals }

/-- The number of individuals from which an abstraction is worth a try -/
def minIndividuals : Nat := 1000

/-- Guess one object for all individuals, with a separate node per literal.
Unlisted nominals denote node zero. Give every class and object role its
full interpretation on that singleton. The full check can reject any of
these guesses, in particular when two classes are disjoint. -/
def singleton? (K : KB) : Option Graph := Id.run do
  let mut labels : Std.HashSet String := {}
  let mut roles : Std.HashSet Role := {}
  let mut props : Std.HashSet Role := {}
  let mut values : Std.HashMap String Nat := {}
  let mut vals := []
  let mut edges : Std.HashSet (Nat × Role × Nat) := {}
  for (a, c) in K.defs do
    labels := labels.insert a
    for b in Define.names c do labels := labels.insert b
    for r in c.roles do roles := roles.insert r
  for (c, d) in K.gcis do
    for e in [c, d] do
      for b in Define.names e do labels := labels.insert b
      for r in e.roles do roles := roles.insert r
    if let .ex r (.data (.value v)) := d then
      props := props.insert r
      let key := (DAtom.value v).toStr
      if !values.contains key then
        let n := values.size + 1
        -- Bound the work of checking distinct values on a speculative graph.
        if n > 4096 then return none
        values := values.insert key n
        vals := (n, v) :: vals
      edges := edges.insert (0, r, values.getD key 0)
  for r in roles do
    if !props.contains r then edges := edges.insert (0, r, 0)
  return some { labels := #[labels.toList] ++ Array.replicate values.size [], edges := edges.toList, vals }

/-- Keep the individuals distinct when their data properties are functional.
Project object assertions into EL, seeding atomic domains and ranges before
saturation, then attach one node per literal value. -/
private def literalModel? (K : KB) (A : ABox) (tbox : List (Concept × Concept)) : Option Graph := Id.run do
  if !K.defs.isEmpty || !A.order.any (fun a => !(A.inds.getD a {}).data.isEmpty) then return none
  let mut dom : Std.HashMap Role (List String) := {}
  let mut ran : Std.HashMap Role (List String) := {}
  for (c, d) in tbox do
    match c, d with
    | .ex r .top, .atom b => dom := dom.insert r (b :: dom.getD r [])
    | .top, .all r (.atom b) => ran := ran.insert r (b :: ran.getD r [])
    | .atom _, .atom _ | .atom _, .neg _ | .top, .all .. | .top, .atMost .. => pure ()
    | _, _ => return none
  let mut gcis := tbox
  for a in A.order do
    let i := A.inds.getD a {}
    for c in i.concepts do gcis := (.nom a, c) :: gcis
    for (r, b) in i.out do
      gcis := (.nom a, .ex r (.nom b)) :: gcis
      for c in dom.getD r [] do gcis := (.nom a, .atom c) :: gcis
      for c in ran.getD r [] do gcis := (.nom b, .atom c) :: gcis
    for (r, _) in i.data do
      for c in dom.getD r [] do gcis := (.nom a, .atom c) :: gcis
  let some g := EL.hybrid? { K with gcis } false | return none
  let nodes := Graph.nomTable g
  let mut labels := g.labels
  let mut vals := []
  let mut edges := g.edges
  let mut values : Std.HashMap String Nat := {}
  for a in A.order do
    for (r, v) in (A.inds.getD a {}).data do
      let key := (DAtom.value v).toStr
      if !values.contains key then
        values := values.insert key labels.size
        vals := (labels.size, v) :: vals
        labels := labels.push []
      edges := (nodes.getD a 0, r, values.getD key 0) :: edges
  return some { g with labels, vals, edges }

/-- Consistency evidence and a smaller graph to try as a seed for the TBox. -/
structure Witness (K : KB) where
  full : Graph
  nonempty : 0 < full.n
  ok : Graph.check K full = true
  seed : Graph

private def accept (K : KB) (g seed : Graph) (tr : Bool) (how : String) : Option (Witness K) :=
  let g := if tr then dbgTrace s!"trace: abstraction: {how}, {g.n} nodes" fun _ => g else g
  if hn : 0 < g.n then
    if h : Graph.checkLocal K g = true then some ⟨g, hn, Graph.checkLocal_sound K g h, seed⟩ else none
  else none

/-- Assign each individual to its representative in the saturated graph.
Even when types hide differences in the assertions, the original KB must pass. -/
private def shared? (K small : KB) (A : ABox) (t : Types) (tr : Bool) : Option (Witness K) := do
  guard ((EL.inclusions small).all fun p => EL.isEL p.1 && EL.isELRight p.2)
  let g ← EL.hybrid? small false
  let m := Graph.nomTable g
  let noms := A.order.toList.map fun a => (a, m.getD t.reps[t.of.getD a 0]! 0)
  accept K { g with noms := noms ++ g.noms } g tr "shared representatives"

/-- Try increasingly detailed proposals. Only a checked graph licenses a split. -/
def checked? (K : KB) (fuel : Nat) (tr : Bool := false) : Option (Witness K) := Id.run do
  let (abox, tbox) := K.gcis.partition fun p => p.1 matches .nom _
  if abox.length < minIndividuals then return none
  if let some g := singleton? K then
    if let some w := accept K g g tr "one object" then return some w
  let A : ABox := abox.foldl (fun A p => match p.1 with | .nom a => A.add a p.2 | _ => A) {}
  if A.order.size < minIndividuals then return none
  if let some g := literalModel? K A tbox then
    if let some w := accept K g g tr "literal model" then return some w
  let fixed : Std.HashSet String :=
    (tbox.flatMap (fun p => p.1.noms ++ p.2.noms) ++ K.defs.flatMap (·.2.noms)).foldl (·.insert ·) {}
  let t := types A fixed
  let t := if tr then dbgTrace s!"trace: abstraction: {A.order.size} individuals, {t.reps.size} types" fun _ => t else t
  if 4 * t.reps.size > A.order.size then return none
  let K' := abstractKB K tbox A t
  if let some w := shared? K K' A t tr then return some w
  return match isSatI K' .top fuel with
  | .sat g _ _ =>
    let g := if tr then dbgTrace s!"trace: abstraction: model of the types, {g.n} nodes" fun _ => g else g
    accept K (unfold A t g) g tr "unfolded"
  | .unsat _ => if tr then dbgTrace "trace: abstraction: unsatisfiable" fun _ => none else none
  | .unknown w => if tr then dbgTrace s!"trace: abstraction: unknown, {w}" fun _ => none else none

/-- The checked full graph and the candidate seed, without the proof fields. -/
def model? (K : KB) (fuel : Nat) (tr : Bool := false) : Option (Graph × Graph) :=
  (checked? K fuel tr).map fun w => (w.full, w.seed)

end Abstract

end Dali
