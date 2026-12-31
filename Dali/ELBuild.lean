import Dali.ELCert
import Dali.SHI

/-!
# Writing EL certificates (v0.57)

A saturation on concepts that records, for every fact C ⊑ D it derives, the `ELStep` that gives it.
Nothing here is proved: `ELCert.check` recomputes every step, so a mistake here costs an answer,
never a wrong one.

The calculus is that of ELK. Every name to classify is a context; so is every filler E of an
existential C ⊑ ∃r.E that comes from the right side of an axiom ("positive"): such a fact is a link
from C to E. Conjunctions and existentials are put together only when they occur on a left side, so
that the closure is finite.
-/

namespace Dali
open Concept

namespace ELBuild

/-- Subconcepts that occur on a left side, where ⊓ and ∃ are put together -/
partial def leftSubs (c : Concept) (s : Std.HashSet Concept) : Std.HashSet Concept :=
  if s.contains c then s else
  let s := s.insert c
  match c with
  | .and d e => leftSubs e (leftSubs d s)
  | .ex _ d => leftSubs d s
  | _ => s

structure B where
  steps : Array ELStep := #[]
  facts : Array (Concept × Concept) := #[]
  idx : Std.HashMap (Concept × Concept) Nat := {}
  /-- The subsumers of each context found so far, with their facts -/
  sups : Std.HashMap Concept (List (Concept × Nat)) := {}
  /-- Links into E: (C, r, n) where fact n is C ⊑ ∃r.E -/
  linksIn : Std.HashMap Concept (List (Concept × Role × Nat)) := {}
  /-- Links out of C: (r, E, n) where fact n is C ⊑ ∃r.E -/
  linksOut : Std.HashMap Concept (List (Role × Concept × Nat)) := {}
  ctx : Std.HashSet Concept := {}
  /-- Facts to process, positive or not -/
  queue : Array (Nat × Bool) := #[]
  posDone : Std.HashSet Nat := {}
  seen : Std.HashSet Nat := {}
  /-- The facts of the axioms, by the index of the inclusion -/
  axFact : Std.HashMap Nat Nat := {}

/-- The static part: what the axioms and the role box ask for -/
structure Ctx where
  axs : Std.HashMap Concept (List (Nat × Concept))
  conjL : Std.HashMap Concept (List (Concept × Concept × Bool))
  /-- Join ∃r.D and ∀r.E only for a requested ∃r.(D ⊓ E). -/
  exAllL : Std.HashMap Concept (List (Concept × Concept × Bool))
  left : Std.HashSet Concept
  incl : List (Nat × Role × Role)
  chains : List (Nat × Role × Role × Role)
  trans : List (Nat × Role)

def B.add (b : B) (s : ELStep) (f : Concept × Concept) (pos : Bool) : B × Nat :=
  match b.idx[f]? with
  | some n =>
    if pos && !b.posDone.contains n then ({ b with queue := b.queue.push (n, true) }, n) else (b, n)
  | none =>
    let n := b.facts.size
    ({ b with steps := b.steps.push s, facts := b.facts.push f, idx := b.idx.insert f n
              queue := b.queue.push (n, pos) }, n)

def B.addAx (b : B) (k : Nat) (f : Concept × Concept) : B × Nat :=
  match b.axFact[k]? with
  | some n => (b, n)
  | none =>
    let n := b.facts.size
    match b.idx[f]? with
    | some m => ({ b with axFact := b.axFact.insert k m }, m)
    | none => ({ b with steps := b.steps.push (.ax k), facts := b.facts.push f, idx := b.idx.insert f n
                        axFact := b.axFact.insert k n }, n)

/-- A context: C ⊑ C and C ⊑ ⊤ -/
def B.context (b : B) (c : Concept) : B :=
  if b.ctx.contains c then b else
  let b := { b with ctx := b.ctx.insert c }
  let (b, _) := b.add (.refl c) (c, c) true
  (b.add (.top c) (c, .top) true).1

/-- Through the link l (A ⊑ ∃r.E), the subsumer F of E (fact m) -/
def linkStep (X : Ctx) (b : B) (l : Nat) (a : Concept) (r : Role) (f : Concept) (m : Nat) : B :=
  if f == .bot then
    let (b, n) := b.add (.exMono l m) (a, .ex r .bot) false
    (b.add (.exBot n) (a, .bot) false).1
  else if X.left.contains (.ex r f) then (b.add (.exMono l m) (a, .ex r f) false).1
  else b

/-- Process fact n -/
def step (X : Ctx) (b : B) (n : Nat) (pos : Bool) : B := Id.run do
  let (c, d) := b.facts[n]!
  let mut b := b
  -- Done once per fact; a fact can come back once more to be processed as positive
  if !b.seen.contains n then
      b := { b with seen := b.seen.insert n, sups := b.sups.insert c ((d, n) :: b.sups.getD c []) }
      for (k, e) in X.axs.getD d [] do
        let (b', a) := b.addAx k (d, e)
        b := (b'.add (.trans n a) (c, e) true).1
      for (y, xy, first) in X.conjL.getD d [] do
        if let some m := b.idx[(c, y)]? then
          b := (b.add (if first then .andI n m else .andI m n) (c, xy) false).1
      for (other, goal, first) in X.exAllL.getD d [] do
        if let some m := b.idx[(c, other)]? then
          b := (b.add (if first then .exAll n m else .exAll m n) (c, goal) false).1
      for (a, r, l) in b.linksIn.getD c [] do
        b := linkStep X b l a r d n
      -- Disjointness: C ⊑ D next to C ⊑ ¬D
      match d with
      | .neg e => if let some m := b.idx[(c, e)]? then b := (b.add (.clash m n) (c, .bot) false).1
      | _ => if let some m := b.idx[(c, Concept.neg d)]? then b := (b.add (.clash n m) (c, .bot) false).1
  if pos && !b.posDone.contains n then
    b := { b with posDone := b.posDone.insert n }
    match d with
    | .and x y =>
      b := (b.add (.andL n) (c, x) true).1
      b := (b.add (.andR n) (c, y) true).1
    | .ex r e =>
      b := { b with linksIn := b.linksIn.insert e ((c, r, n) :: b.linksIn.getD e [])
                    linksOut := b.linksOut.insert c ((r, e, n) :: b.linksOut.getD c []) }
      b := b.context e
      for (f, m) in b.sups.getD e [] do
        b := linkStep X b n c r f m
      for (k, r', s) in X.incl do
        if r' == r then b := (b.add (.exRole n k) (c, .ex s e) true).1
      for (k, r₁, r₂, t) in X.chains do
        if r₁ == r then
          for (s, g, m) in b.linksOut.getD e [] do
            if s == r₂ then b := (b.add (.exChain n m k) (c, .ex t g) true).1
        if r₂ == r then
          for (a, s, l) in b.linksIn.getD c [] do
            if s == r₁ then b := (b.add (.exChain l n k) (a, .ex t e) true).1
      for (k, t) in X.trans do
        if t == r then
          for (s, g, m) in b.linksOut.getD e [] do
            if s == t then b := (b.add (.exTrans n m k) (c, .ex t g) true).1
          for (a, s, l) in b.linksIn.getD c [] do
            if s == t then b := (b.add (.exTrans l n k) (a, .ex t e) true).1
    | _ => pure ()
  return b

def ctxOf (K : KB) (atomicOnly : Bool := false) : Ctx :=
  let incs := (EL.inclusions K).zipIdx
  -- Keep original axiom numbers for the certificate checker.
  let incs := if atomicOnly then incs.filter (fun
    | ((.atom _, .atom _), _) => true
    | _ => false) else incs
  let left := incs.foldl (fun s (p, _) => leftSubs p.1 s) {}
  { axs := incs.foldl (fun m (p, k) => m.insert p.1 ((k, p.2) :: m.getD p.1 [])) {}
    left
    exAllL := left.fold (fun m c => match c with
      | .ex r (.and d e) =>
        let a := Concept.ex r d
        let b := Concept.all r e
        (m.insert a ((b, c, true) :: m.getD a [])).insert b ((a, c, false) :: m.getD b [])
      | _ => m) {}
    conjL := incs.foldl (fun m (p, _) =>
      (leftSubs p.1 {}).fold (fun m c => match c with
        | .and x y => (m.insert x ((y, c, true) :: m.getD x [])).insert y ((x, c, false) :: m.getD y [])
        | _ => m) m) {}
    incl := K.rbox.incl.zipIdx.map fun ((r, s), k) => (k, r, s)
    chains := K.rbox.chains.zipIdx.filterMap fun (p, k) => match p with
      | ([r₁, r₂], t) => some (k, r₁, r₂, t)
      | _ => none
    trans := K.rbox.trans.zipIdx.map fun (t, k) => (k, t) }

/-- Saturate from the contexts `cs`; `none` out of fuel. The conjunctions on left sides are
deduplicated per pair: `conjL` may list one twice, which only repeats a lookup. -/
def build (K : KB) (cs : List Concept) (fuel : Nat := 50000000)
    (atomicOnly : Bool := false) : Option B := Id.run do
  let X := ctxOf K atomicOnly
  let mut b : B := cs.foldl B.context {}
  let mut i := 0
  for _ in [0:fuel] do
    if h : i < b.queue.size then
      let (n, pos) := b.queue[i]
      i := i + 1
      b := step X b n pos
    else return some b
  return none

end ELBuild

end Dali
