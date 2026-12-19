import Dali.SHI

/-!
# Classification (v0.7)

Classifying a TBox means computing, for every concept name, its equivalent names and its direct
superclasses. Every edge of the computed hierarchy is certified:

- **A ⊑ B** comes from `isSubI`, i.e. with a proof of `K.Sub A B`;
- **A ⋢ B** comes from a model checked against the KB (`CModel`) with a node where A holds and B
  does not (`CModel.refute`).

The checked models come for free: the satisfiability test of each name returns one, and each
failed subsumption test returns a counter-model. A model refutes every pair (A, B) with A true
and B false at some node, so most pairs never need a subsumption test of their own. This is the
cheap half of "model merging" in Pellet and FaCT++; unlike there, it needs no completeness
argument, because the models are real models of the KB.
-/

namespace Dali
open Concept

/-- A finite graph that the checker accepted as a model of K -/
structure CModel (K : KB) where
  g : Graph
  ok : Graph.check K g = true

def CModel.of? (K : KB) (g : Graph) : Option (CModel K) :=
  if h : Graph.check K g = true then some ⟨g, h⟩ else none

/-- A checked model with a node where c holds and d does not refutes K ⊨ c ⊑ d -/
theorem CModel.refute {K : KB} (m : CModel K) {c d : Concept} {i : Nat} (hi : i < m.g.n)
    (hc : m.g.holds K.rbox c i = true) (hd : m.g.holds K.rbox d i = false) : ¬ K.Sub c d := by
  intro hs
  have := hs _ (Graph.check_sound K m.g m.ok) ⟨i, hi⟩ ((Graph.holds_iff _ _ c ⟨i, hi⟩).1 hc)
  rw [← Graph.holds_iff] at this
  rw [this] at hd
  exact Bool.noConfusion hd

/-- What is known about one pair of names -/
inductive Rel (K : KB) (c d : Concept) where
  | sub (h : K.Sub c d)
  | notSub (h : ¬ K.Sub c d)
  | unknown

structure Stats where
  satTests : Nat := 0
  subTests : Nat := 0
  models : Nat := 0
  unknown : Nat := 0
  deriving Repr

/-- The result of classification. `sub i j` says whether names[i] ⊑ names[j] was proved;
`unsat i` whether names[i] was proved unsatisfiable; `unk` lists names or pairs left undecided. -/
structure Hier where
  names : Array String
  sub : Array (Array Bool)
  unsat : Array Bool
  unk : List String
  stats : Stats

def nameConcept (a : String) : Concept :=
  if a == "TOP" then .top else if a == "BOTTOM" then .bot else .atom a

/-- Refine the candidate superclasses with one checked model: at every node, a name true there can
only be subsumed by names true there. Returns, for each name, the names still possible. -/
def refine {K : KB} (names : Array String) (m : CModel K) (cand : Array (Option (Array Bool))) :
    Array (Option (Array Bool)) := Id.run do
  let mut cand := cand
  let cs := names.map nameConcept
  for i in [0:m.g.n] do
    let tv := cs.map fun c => m.g.holds K.rbox c i
    for a in [0:names.size] do
      if tv[a]! then
        cand := cand.modify a fun
          | some s => some (s.zipWith (· && ·) tv)
          | none => none
  return cand

/-- The certified relations behind `refine`: a model with a node where A holds and B does not -/
def refuteWith {K : KB} (m : CModel K) (c d : Concept) : Option (PLift (¬ K.Sub c d)) :=
  (List.range m.g.n).findSome? fun i =>
    if hi : i < m.g.n then
      if hc : m.g.holds K.rbox c i = true then
        if hd : m.g.holds K.rbox d i = false then some ⟨m.refute hi hc hd⟩ else none
      else none
    else none

def classify (K : KB) (names0 : List String) (fuel : Nat := defaultFuel) : Hier := Id.run do
  let names := (["TOP", "BOTTOM"] ++ names0.filter (fun a => a != "TOP" && a != "BOTTOM")).toArray
  let n := names.size
  let mut st : Stats := {}
  let mut unsat := Array.replicate n false
  let mut unk : List String := []
  -- candidate superclasses: none = not yet satisfiable-tested (or unsat / unknown)
  let mut cand : Array (Option (Array Bool)) := Array.replicate n none
  let mut models : Array (CModel K) := #[]
  -- 1. satisfiability of every name, collecting checked models
  for a in [0:n] do
    st := { st with satTests := st.satTests + 1 }
    match isSatI K (nameConcept names[a]!) fuel with
    | .unsat _ => unsat := unsat.set! a true
    | .sat g _ _ =>
      cand := cand.set! a (some (Array.replicate n true))
      match CModel.of? K g with
      | some m => models := models.push m
      | none => pure ()
    | .unknown _ => unk := names[a]! :: unk
  for m in models do cand := refine names m cand
  -- 2. subsumption tests for the remaining candidates
  let mut sub := Array.replicate n (Array.replicate n false)
  for a in [0:n] do
    if unsat[a]! then
      sub := sub.set! a (Array.replicate n true)
      continue
    sub := sub.modify a (·.set! a true)
    for b in [0:n] do
      if a == b || unsat[b]! then continue
      match cand[a]! with
      | none => continue
      | some s =>
        if !s[b]! then continue
        st := { st with subTests := st.subTests + 1 }
        match isSubI K (nameConcept names[a]!) (nameConcept names[b]!) fuel with
        | .yes _ => sub := sub.modify a (·.set! b true)
        | .no g _ _ =>
          match CModel.of? K g with
          | some m =>
            models := models.push m
            cand := refine names m cand
          | none => pure ()
        | .unknown _ => unk := s!"{names[a]!} ⊑ {names[b]!}" :: unk
  st := { st with models := models.size, unknown := unk.length }
  return { names, sub, unsat, unk := unk.reverse, stats := st }

namespace Hier

def idx (h : Hier) (a : String) : Option Nat := h.names.idxOf? a

/-- Names equivalent to names[i] (including itself); unsatisfiable names are equivalent to BOTTOM -/
def eqv (h : Hier) (i : Nat) : List Nat :=
  (List.range h.names.size).filter fun j => h.sub[i]![j]! && h.sub[j]![i]!

/-- Direct superclasses of names[i], as the union of their equivalence classes -/
def parents (h : Hier) (i : Nat) : List Nat :=
  let n := h.names.size
  let strict := (List.range n).filter fun j => h.sub[i]![j]! && !h.sub[j]![i]!
  strict.filter fun j => !strict.any fun k => h.sub[k]![j]! && !h.sub[j]![k]!

def children (h : Hier) (i : Nat) : List Nat :=
  let n := h.names.size
  let strict := (List.range n).filter fun j => h.sub[j]![i]! && !h.sub[i]![j]!
  strict.filter fun j => !strict.any fun k => h.sub[j]![k]! && !h.sub[k]![j]!

end Hier

end Dali
