import Dali.KB
import Std.Data.HashSet

/-!
# What a knowledge base looks like

Cheap features of a knowledge base, taken in one pass. They are meant for choosing optimizations
by the shape of the input: which pay off is a matter of measurement (`docs/2026-12-27-profile-guided-selection.md`),
and each choice only changes how the search runs, never what the checker accepts.

`Dali.optOff` reads the environment variable `DALI_OFF` (a comma separated list such as
`index,rows`) so that an experiment can switch one optimization off in the same binary. The kernel
sees the plain definition (nothing is off), the compiled code reads the variable.
-/

namespace Dali
open Concept

/-- Is the optimization named `name` switched off by `DALI_OFF`? -/
unsafe def optOffFast (name : String) : Bool :=
  match unsafeBaseIO (IO.getEnv "DALI_OFF") with
  | some s => (s.splitOn ",").contains name
  | none => false

@[implemented_by optOffFast]
def optOff (_name : String) : Bool := false

/-- Is the feature named `name` switched on by `DALI_ON` (a comma separated list)? -/
unsafe def optOnFast (name : String) : Bool :=
  match unsafeBaseIO (IO.getEnv "DALI_ON") with
  | some s => (s.splitOn ",").contains name
  | none => false

@[implemented_by optOnFast]
def optOn (_name : String) : Bool := false

structure Profile where
  defs : Nat := 0
  gcis : Nat := 0
  /-- Inclusions whose left side is a name -/
  atomLhs : Nat := 0
  /-- Inclusions whose left side is a nominal: the assertions of the ABox -/
  nomLhs : Nat := 0
  /-- Distinct class and role names -/
  names : Nat := 0
  roles : Nat := 0
  /-- Role axioms of the RBox -/
  rboxAxioms : Nat := 0
  /-- Nodes of all concepts, a measure of the size -/
  size : Nat := 0
  /-- The widest conjunction -/
  maxAnd : Nat := 0
  usesOr : Bool := false
  usesAll : Bool := false
  usesNeg : Bool := false
  usesCard : Bool := false
  usesNom : Bool := false
  usesSelf : Bool := false
  usesData : Bool := false
  usesInv : Bool := false
  /-- Only ⊓, ∃, names and ⊤ on either side (a name definition is allowed), no inverse or disjoint roles -/
  isEL : Bool := false
  deriving Repr

private structure Acc where
  size : Nat := 0
  maxAnd : Nat := 0
  usesOr : Bool := false
  usesAll : Bool := false
  usesNeg : Bool := false
  usesCard : Bool := false
  usesNom : Bool := false
  usesSelf : Bool := false
  usesData : Bool := false
  names : Std.HashSet String := {}
  roles : Std.HashSet String := {}

/-- Width of the conjunction that starts at `c` -/
private def andWidth : Concept → Nat
  | .and c d => andWidth c + andWidth d
  | _ => 1

private def scan : Concept → Acc → Acc
  | .top, a | .bot, a => { a with size := a.size + 1 }
  | .atom n, a => { a with size := a.size + 1, names := a.names.insert n }
  | .nom n, a => { a with size := a.size + 1, usesNom := true, names := a.names.insert n }
  | .self r, a => { a with size := a.size + 1, usesSelf := true, roles := a.roles.insert r }
  | .data _, a => { a with size := a.size + 1, usesData := true }
  | .neg c, a => scan c { a with size := a.size + 1, usesNeg := true }
  | .and c d, a => scan d (scan c { a with size := a.size + 1, maxAnd := max a.maxAnd (andWidth (.and c d)) })
  | .or c d, a => scan d (scan c { a with size := a.size + 1, usesOr := true })
  | .ex r c, a => scan c { a with size := a.size + 1, roles := a.roles.insert r }
  | .all r c, a => scan c { a with size := a.size + 1, usesAll := true, roles := a.roles.insert r }
  | .atLeast _ r c, a | .atMost _ r c, a => scan c { a with size := a.size + 1, usesCard := true, roles := a.roles.insert r }

private def elConcept : Concept → Bool
  | .top | .atom _ => true
  | .and c d => elConcept c && elConcept d
  | .ex _ c => elConcept c
  | _ => false

def KB.profile (K : KB) : Profile :=
  let a := K.defs.foldl (fun a p => scan p.2 { a with names := a.names.insert p.1 }) ({} : Acc)
  let a := K.gcis.foldl (fun a p => scan p.2 (scan p.1 a)) a
  let b := K.rbox
  let a := { a with roles := (b.incl.foldl (fun (s : Std.HashSet String) (p : Role × Role) => (s.insert p.1).insert p.2) a.roles) }
  let a := { a with roles := (b.inv.foldl (fun (s : Std.HashSet String) (p : Role × Role) => (s.insert p.1).insert p.2) a.roles) }
  let a := { a with roles := b.trans.foldl (·.insert ·) a.roles }
  { defs := K.defs.length, gcis := K.gcis.length
    atomLhs := (K.gcis.filter fun p => match p.1 with | .atom _ => true | _ => false).length
    nomLhs := (K.gcis.filter fun p => match p.1 with | .nom _ => true | _ => false).length
    names := a.names.size, roles := a.roles.size
    rboxAxioms := b.incl.length + b.trans.length + b.inv.length + b.chains.length + b.disj.length
    size := a.size, maxAnd := a.maxAnd
    usesOr := a.usesOr, usesAll := a.usesAll, usesNeg := a.usesNeg, usesCard := a.usesCard
    usesNom := a.usesNom, usesSelf := a.usesSelf, usesData := a.usesData
    usesInv := !b.inv.isEmpty
    isEL := K.defs.all (fun p => elConcept p.2) && K.gcis.all (fun p => elConcept p.1 && elConcept p.2)
      && b.inv.isEmpty && b.disj.isEmpty }

/-- One line for logs: `key=value` pairs -/
def Profile.line (p : Profile) : String :=
  let b := fun (x : Bool) => if x then "1" else "0"
  s!"profile: defs={p.defs} gcis={p.gcis} atomLhs={p.atomLhs} nomLhs={p.nomLhs} names={p.names} roles={p.roles} " ++
  s!"rbox={p.rboxAxioms} size={p.size} maxAnd={p.maxAnd} or={b p.usesOr} all={b p.usesAll} neg={b p.usesNeg} " ++
  s!"card={b p.usesCard} nom={b p.usesNom} self={b p.usesSelf} data={b p.usesData} inv={b p.usesInv} el={b p.isEL}"

end Dali
