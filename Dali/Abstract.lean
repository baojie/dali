import Dali.SHI
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# ABox abstraction: one model for a large ABox from one individual per type

Individuals with the same asserted concepts and the same kinds of assertions (roles out, roles in,
data properties) are represented by one of them. The search finds a model of this small knowledge
base, and the model is unfolded again: every individual gets a node with the labels of its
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

/-- A candidate model of K from a model of one individual per type, and that model. `none` for a small ABox, when
the types are not much fewer than the individuals, or when the search finds no model. -/
def model? (K : KB) (fuel : Nat) (tr : Bool := false) : Option (Graph × Graph) :=
  let isAss := fun (p : Concept × Concept) => match p.1 with | .nom _ => true | _ => false
  let (abox, tbox) := K.gcis.partition isAss
  if abox.length < minIndividuals then none else
  let A : ABox := abox.foldl (fun A p => match p.1 with | .nom a => A.add a p.2 | _ => A) {}
  if A.order.size < minIndividuals then none else
  let fixed : Std.HashSet String :=
    (tbox.flatMap (fun p => p.1.noms ++ p.2.noms) ++ K.defs.flatMap (·.2.noms)).foldl (·.insert ·) {}
  let t := types A fixed
  let t := if tr then dbgTrace s!"trace: abstraction: {A.order.size} individuals, {t.reps.size} types" fun _ => t else t
  if 4 * t.reps.size > A.order.size then none else
  let K' := abstractKB K tbox A t
  match isSatI K' .top fuel with
  | .sat g _ _ =>
    let g := if tr then dbgTrace s!"trace: abstraction: model of the types, {g.n} nodes" fun _ => g else g
    some (unfold A t g, g)
  | .unsat _ => if tr then dbgTrace "trace: abstraction: unsatisfiable" fun _ => none else none
  | .unknown w => if tr then dbgTrace s!"trace: abstraction: unknown, {w}" fun _ => none else none

end Abstract

end Dali
