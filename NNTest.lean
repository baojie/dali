import Dali.SHI
open Dali

private def expect (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

def main : IO Unit := do
  let c := Concept.atom "C"
  let k : KB := { rbox := { inv := [("r", "s")] } }
  let t := k.absorb
  let g : CG := {
    size := 2, edges := [(1, "r", 0)],
    facts := [(0, .nom "a"), (0, .atMost 2 "s" c), (1, c)] }
  let find := findAct k t (FCtx.make k t)
  let .choose 0 (.atLeast 1 "s" _) := find g | throw (IO.userError "no lower cut")
  let .two l z := exec k t g (find g) | throw (IO.userError "invalid cut")
  -- ≤0 s.C is written as ∀s.¬C (v0.24): the predecessor gets ¬C, which closes the branch
  let .one z' := exec k t z (find z) | throw (IO.userError "zero branch: no propagation")
  expect (match find z' with | .clash 1 _ => true | _ => false) "zero branch did not close"
  let .choose 0 (.atMost 1 "s" _) := find l | throw (IO.userError "no upper cut")
  let .two one two := exec k t l (find l) | throw (IO.userError "invalid upper cut")
  for (b, n) in [(one, 1), (two, 2)] do
    let .ge 0 count "s" _ := find b | throw (IO.userError "no representatives")
    expect (count == n) "wrong cardinality"
    let .one named := exec k t b (find b) | throw (IO.userError "invalid generation")
    expect (named.roots.length == n && named.pairNeq named.roots) "missing distinct roots"
    expect (named.roots.all fun j => named.view.st[j]! == .live) "blocked root"
    let .merge 1 a := find named | throw (IO.userError "no predecessor merge")
    expect (named.roots.contains a) "merge target was not a root"
    let .two _ apart := exec k t named (find named) | throw (IO.userError "invalid merge")
    if n == 1 then
      expect (match find apart with | .clashLe .. => true | _ => false) "missing clash"
    else
      expect (match find apart with | .merge 1 z => z != a | _ => false) "missed alternative"
  -- The original query must remain at index zero even when it is the predecessor.
  let pred : CG := {
    size := 3, edges := [(0, "r", 1), (1, "s", 2)], roots := [2],
    facts := [(1, .nom "a"), (1, .atMost 1 "s" c), (0, c), (2, c)] }
  let .merge 0 2 := find pred | throw (IO.userError "would discard query root")
  let .two merged _ := exec k t pred (find pred) | throw (IO.userError "invalid root merge")
  expect (merged.roots.contains 0 && merged.view.st[0]! == .live) "lost root status"
  let base := k.inst "a" (.atMost 1 "s" c)
  let sat := (base.inst "b" c).rel "b" "r" "a"
  let bad := ((sat.inst "d" c).rel "d" "r" "a").inst "d" (.neg (.nom "b"))
  expect (match isSatI sat .top with | .sat .. => true | _ => false) "sat case"
  expect (match isSatI bad .top with | .unsat .. => true | _ => false) "unsat case"
  -- Without a blockable predecessor NN does not apply: successors stay blockable, so an
  -- infinite chain below a named node still ends (Pellet misc/parents.owl diverged here).
  let person := Concept.atom "P"
  let male := Concept.atom "M"
  let chain : KB := {
    rbox := { incl := [("f", "p"), ("m", "p")] }
    gcis := [(person, .and (.atLeast 2 "p" .top) (.atMost 2 "p" .top)),
      (person, .and (.ex "f" (.and person male)) (.ex "m" (.and person (.neg male))))] }
  expect (match isSatI (chain.inst "bob" person) .top 2000 with | .sat .. => true | _ => false)
    "successors of a named node were not blocked"
  IO.println "NN cuts, distinct roots, merges and both final certificates passed."
