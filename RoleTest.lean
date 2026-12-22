import Dali.Entail

/-! Self and role axioms (v0.14): fixed cases with both kinds of certificate, forged steps, model
checks, and random comparisons of equivalent formulations. Usage: daliroletest [CASES] [SEED] -/
open Dali

private def expect (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private inductive Ans | sat | unsat | unknown deriving BEq

private def ans {K c} : KVerdict K c → Ans
  | .sat .. => .sat
  | .unsat _ => .unsat
  | .unknown _ => .unknown

private def goal {K gs} : Entail.Verdict K gs → Option Bool
  | .yes _ => some true
  | .no _ => some false
  | .unknown _ => none

private def A := Concept.atom "A"
private def inv := [("r", "r-")]
private def irreflexive : Concept × Concept := (.top, .neg (.self "r"))
private def endless : Concept × Concept := (.top, .ex "r" .top)

private def fixed : IO Unit := do
  expect (ans (isSatI {} (.and (.self "r") (.all "r" .bot))) == .unsat) "Self gives a successor"
  expect (ans (isSatI {} (.and (.self "r") (.and A (.all "r" (.neg A))))) == .unsat) "Self reaches itself"
  expect (ans (isSatI {} (.and (.self "r") (.atMost 1 "r" .top))) == .sat) "Self counts once"
  expect (ans (isSatI {} (.and (.self "r") (.and A (.and (.atMost 1 "r" .top) (.ex "r" (.neg A)))))) == .unsat)
    "Self takes up the only neighbor"
  let sub : KB := { rbox.incl := [("r", "s")] }
  expect (ans (isSatI sub (.and (.self "r") (.neg (.self "s")))) == .unsat) "Self along the hierarchy"
  expect (ans (isSatI sub (.and (.self "s") (.neg (.self "r")))) == .sat) "hierarchy reversed"
  -- {a} with r(a, a) belongs to ∃r.Self
  let loop := ({} : KB).rel "a" "r" "a"
  expect (goal (Entail.check loop (gs := [.sub (.nom "a") (.self "r")])) == some true) "asserted loop"
  -- An irreflexive or asymmetric role on an endless path needs a cycle of two or three nodes
  let irr : KB := { gcis := [irreflexive, endless] }
  let asym : KB := { rbox := { inv, disj := [("r", "r-")] }, gcis := [endless] }
  expect (ans (isSatI irr A) == .sat) "endless irreflexive path"
  expect (ans (isSatI asym A) == .sat) "endless asymmetric path"
  expect (goal (Entail.check asym (gs := [.sub .top (.neg (.self "r"))])) == some true)
    "asymmetric roles are irreflexive"
  expect (goal (Entail.check { irr with rbox.inv := inv } (gs := [.disj "r" "r-"])) == some false)
    "irreflexive roles need not be asymmetric"
  expect (goal (Entail.check asym (gs := [.disj "r-" "r"])) == some true) "disjointness is symmetric"
  let two := (asym.rel "a" "r" "b").rel "b" "r" "a"
  expect (ans (isSatI two .top) == .unsat) "asymmetric cycle of two"
  -- Disjoint roles separate their fillers
  let dis : KB := { rbox.disj := [("f", "m")] }
  let k := (dis.rel "x" "f" "p").rel "x" "m" "l"
  expect (goal (Entail.check k (gs := [.sub (.nom "p") (.neg (.nom "l"))])) == some true) "fillers differ"
  expect (ans (isSatI dis (.and (.and (.ex "f" .top) (.ex "m" .top)) (.and (.all "f" (.nom "o")) (.all "m" (.nom "o"))))) == .unsat)
    "one filler for disjoint roles"
  -- Forged steps
  let g : CG := { facts := [(0, .neg (.self "r"))], edges := [(0, "f", 1), (0, "m", 2)], size := 3 }
  let clash := fun a => match exec dis {} g a with | .clash => true | _ => false
  expect (!clash (.clashDisj 0 1 "f" "m")) "different fillers accepted"
  expect (!clash (.clashDisj 0 1 "f" "f")) "undeclared pair accepted"
  expect (!clash (.clashSelf 0 "r")) "missing loop accepted"
  expect (match exec dis {} g (.selfEdge 0 "r") with | .bad => true | _ => false) "negated Self accepted"
  -- Model checker, direct (three nodes) and indexed (nine)
  for n in [3, 9] do
    let m : Graph := { labels := Array.replicate n [], edges := [(0, "f", 1), (0, "m", 1), (2, "r", 2)] }
    expect (!m.check dis) "model checker missed disjoint roles"
    expect (!m.check { gcis := [irreflexive] }) "model checker missed a loop"
    expect (!m.check { gcis := [(.top, .self "r")] }) "model checker invented a loop"
    expect ({ m with edges := [(0, "f", 1), (0, "m", 2)] }.check dis) "valid model rejected"

private def pick {α : Type} [Inhabited α] (l : List α) (g : StdGen) : α × StdGen :=
  let (i, g) := randNat g 0 (l.length - 1)
  (l[i]!, g)

private partial def rand (d : Nat) (g : StdGen) : Concept × StdGen := Id.run do
  let (k, g) := randNat g 0 (if d == 0 then 3 else 10)
  let (a, g) := pick ["A", "B"] g
  let (r, g) := pick ["r", "s", "r-"] g
  if k == 0 then return (.atom a, g)
  if k == 1 then return (.neg (.atom a), g)
  if k == 2 then return (.self r, g)
  if k == 3 then return (.neg (.self r), g)
  let (c, g) := rand (d - 1) g
  if k ≤ 6 then
    let (e, g) := rand (d - 1) g
    return (if k == 4 then .or c e else .and c e, g)
  if k == 7 then return (.atMost 1 r c, g)
  return (if k == 8 then .all r c else .ex r c, g)

private def compare (title : String) (n : Nat) (g : StdGen) (k1 k2 : KB) : IO StdGen := do
  let mut g := g
  let mut (sat, unsat, unk1, unk2) := (0, 0, 0, 0)
  for _ in [0:n] do
    let (l, g1) := rand 1 g
    let (m, g2) := rand 2 g1
    let (c, g3) := rand 2 g2
    g := g3
    let more := [(l, m), endless]
    let v1 := ans (isSatI { k1 with gcis := k1.gcis ++ more } c 3000)
    let v2 := ans (isSatI { k2 with gcis := k2.gcis ++ more } c 3000)
    if v1 == .unknown then unk1 := unk1 + 1
    if v2 == .unknown then unk2 := unk2 + 1
    if v1 != .unknown && v2 != .unknown then
      expect (v1 == v2) s!"{title}: verdicts differ on {l} ⊑ {m}, {c}"
      if v1 == .sat then sat := sat + 1 else unsat := unsat + 1
  IO.println s!"{title}, {n} cases: both satisfiable {sat}, both unsatisfiable {unsat}, unknown {unk1}/{unk2}"
  return g

def main (args : List String) : IO Unit := do
  fixed
  IO.println "Role axiom cases passed: both certificates, forged steps, model checks."
  let n := (args[0]?.bind String.toNat?).getD 1000
  let g := mkStdGen ((args[1]?.bind String.toNat?).getD 14)
  let base : KB := { rbox := { inv } }
  let g ← compare "Reflexive(r): ⊤ ⊑ ∃r.Self vs. the empty chain" n g
    { base with gcis := [(.top, .self "r")] } { base with rbox.chains := [([], "r")] }
  let g ← compare "r and s disjoint, declared in either order" n g
    { base with rbox.disj := [("r", "s")] } { base with rbox.disj := [("s", "r")] }
  let _ ← compare "Asymmetric(r), with and without the implied irreflexivity" n g
    { base with rbox.disj := [("r", "r-")] } { base with rbox.disj := [("r", "r-")], gcis := [irreflexive] }
