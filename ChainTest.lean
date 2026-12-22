import Dali.Entail

/-! Role chains (v0.13): fixed cases with both kinds of certificate, forged steps, and random
comparisons between equivalent formulations. Usage: dalichaintest [CASES] [SEED] -/
open Dali

private def expect (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private inductive Ans | sat | unsat | unknown deriving BEq

private def res {K c} : KVerdict K c → Ans
  | .sat .. => .sat
  | .unsat _ => .unsat
  | .unknown _ => .unknown

private def goal {K gs} : Entail.Verdict K gs → Option Bool
  | .yes _ => some true
  | .no _ => some false
  | .unknown _ => none

private def fixed : IO Unit := do
  let A := Concept.atom "A"
  let B := Concept.atom "B"
  let uncle : KB := { rbox := { chains := [(["hasParent", "hasBrother"], "hasUncle")] } }
  let q := Concept.and (.ex "hasParent" (.ex "hasBrother" A)) (.all "hasUncle" (.neg A))
  expect (res (isSatI uncle q) == .unsat) "chain not applied"
  expect (res (isSatI {} q) == .sat) "chain applied without the axiom"
  let up := Concept.and A (.ex "hasParent" (.ex "hasBrother" (.all "nephew" (.neg A))))
  let inv := { uncle with rbox.inv := [("hasUncle", "nephew")] }
  expect (res (isSatI inv up) == .unsat) "inverse of a chain role"
  expect (res (isSatI uncle up) == .sat) "inverse without the axiom"
  -- p ∘ q ⊑ p, applied repeatedly; it does not make p transitive
  let pq : KB := { rbox := { chains := [(["p", "q"], "p")] } }
  let far := Concept.ex "p" (.ex "q" (.ex "q" (.ex "q" A)))
  expect (res (isSatI pq (.and far (.all "p" (.neg A)))) == .unsat) "recursive chain"
  expect (goal (Entail.check pq (gs := [.trans "p"])) == some false) "p should not be transitive"
  expect (goal (Entail.check pq (gs := [.chain ["p", "q", "q"] "p"])) == some true) "derived chain"
  expect (goal (Entail.check pq (gs := [.chain ["q", "p"] "p"])) == some false) "reversed chain"
  -- An infinite chain needs blocking, and every node on it is a p-successor of the root
  let loop := { pq with gcis := [(A, .ex "q" A)] }
  expect (res (isSatI loop (.and (.ex "p" A) (.all "p" A))) == .sat) "blocked chain, satisfiable"
  let k2 := { loop with gcis := (A, .ex "q" (.and A B)) :: loop.gcis }
  expect (res (isSatI k2 (.and (.ex "p" A) (.all "p" (.neg B)))) == .unsat) "blocked chain, unsatisfiable"
  -- Transitivity and chains together: x anc y anc z r w needs the implied edge x anc z
  let mix : KB := { rbox := { trans := ["anc"], chains := [(["anc", "r"], "t")] } }
  let two := Concept.ex "anc" (.ex "anc" (.ex "r" A))
  expect (res (isSatI mix (.and two (.all "t" (.neg A)))) == .unsat) "transitive edge in a chain"
  -- Forged steps are rejected
  let g : CG := { facts := [], edges := [(0, "hasParent", 1), (1, "hasBrother", 2)], size := 3 }
  let ok := fun a => match exec uncle {} g a with | .one _ => true | _ => false
  expect (ok (.chain 0 ["hasParent", "hasBrother"] "hasUncle" [1, 2])) "valid step rejected"
  expect (!ok (.chain 0 ["hasParent", "hasBrother"] "hasParent" [1, 2])) "wrong conclusion accepted"
  expect (!ok (.chain 0 ["hasParent", "hasBrother"] "hasUncle" [2, 1])) "wrong path accepted"
  expect (!ok (.chain 0 ["hasParent", "hasBrother"] "hasUncle" [1])) "short path accepted"
  expect (!ok (.chain 0 ["hasParent", "hasParent"] "hasParent" [1, 2])) "unproved transitivity accepted"
  -- A graph that violates a chain is not a model
  let bad : Graph := { labels := #[[], [], []], edges := g.edges }
  expect (!bad.check uncle) "model checker missed a chain"
  expect ({ bad with edges := (0, "hasUncle", 2) :: bad.edges }.check uncle) "valid model rejected"
  -- The same two checks through the indexed checker (eight or more nodes)
  let bad := { bad with labels := Array.replicate 9 [] }
  expect (!bad.check uncle) "indexed checker missed a chain"
  expect ({ bad with edges := (0, "hasUncle", 2) :: bad.edges }.check uncle) "indexed: valid model rejected"

private def pick {α : Type} [Inhabited α] (l : List α) (g : StdGen) : α × StdGen :=
  let (i, g) := randNat g 0 (l.length - 1)
  (l[i]!, g)

private def names := ["r", "s", "t", "r-"]

private partial def rand (d : Nat) (g : StdGen) : Concept × StdGen := Id.run do
  let (k, g) := randNat g 0 (if d == 0 then 1 else 7)
  let (a, g) := pick ["A", "B"] g
  if k == 0 then return (.atom a, g)
  if k == 1 then return (.neg (.atom a), g)
  let (c, g) := rand (d - 1) g
  if k ≤ 3 then
    let (e, g) := rand (d - 1) g
    return (if k == 2 then .and c e else .or c e, g)
  let (r, g) := pick names g
  return (if k ≤ 5 then .ex r c else .all r c, g)

private def compare (title : String) (n : Nat) (g : StdGen)
    (make : StdGen → (RBox × RBox) × StdGen) : IO StdGen := do
  let mut g := g
  let mut (sat, unsat, unk1, unk2) := (0, 0, 0, 0)
  for _ in [0:n] do
    let ((r1, r2), g1) := make g
    let (l, g2) := rand 1 g1
    let (m, g3) := rand 2 g2
    let (c, g4) := rand 3 g3
    let (r, g5) := pick names g4
    let (u, g6) := pick names g5
    let (d, g7) := rand 1 g6
    g := g7
    -- The second GCI forces an infinite path, so blocking always matters
    let gcis := [(l, m), (.top, .ex r .top)]
    let c := Concept.and c (.and (.ex u .top) (.all u d))
    let v1 := res (isSatI { rbox := r1, gcis } c 3000)
    let v2 := res (isSatI { rbox := r2, gcis } c 3000)
    if v1 == .unknown then unk1 := unk1 + 1
    if v2 == .unknown then unk2 := unk2 + 1
    if v1 != .unknown && v2 != .unknown then
      expect (v1 == v2) s!"{title}: verdicts differ on {c}"
      if v1 == .sat then sat := sat + 1 else unsat := unsat + 1
  IO.println s!"{title}, {n} cases: both satisfiable {sat}, both unsatisfiable {unsat}, unknown {unk1}/{unk2}"
  return g

def main (args : List String) : IO Unit := do
  fixed
  IO.println "Role chain cases passed: both certificates, inverses, blocking, forged steps, model checks."
  let n := (args[0]?.bind String.toNat?).getD 1000
  let g := mkStdGen ((args[1]?.bind String.toNat?).getD 13)
  let inv := [("r", "r-")]
  let g ← compare "Trans(r) vs. r ∘ r ⊑ r" n g fun g =>
    (({ inv, trans := ["r"] }, { inv, chains := [(["r", "r"], "r")] }), g)
  let _ ← compare "r₁ ∘ r₂ ∘ r₃ ⊑ t vs. two chains through a new role" n g fun g =>
    let (a, g) := pick names g
    let (b, g) := pick names g
    let (c, g) := pick names g
    (({ inv, chains := [([a, b, c], "t")] }, { inv, chains := [([a, b], "x"), (["x", c], "t")] }), g)
