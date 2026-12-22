import Dali.Entail
import Dali.Define

/-! Definitions among the GCIs (v0.20): fixed cases for `KB.define`, and random comparisons of a
knowledge base with its rewritten form. Usage: dalidefinetest [CASES] [SEED] -/
open Dali

private def expect (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private inductive Ans | sat | unsat | unknown deriving BEq

private def res {K c} : KVerdict K c → Ans
  | .sat .. => .sat
  | .unsat _ => .unsat
  | .unknown _ => .unknown

private def fixed : IO Unit := do
  let a := Concept.atom "A"
  let b := Concept.atom "B"
  let p := Concept.atom "P"
  let q := Concept.atom "Q"
  let pq := Concept.and p q
  let shape := fun (gcis : List (Concept × Concept)) =>
    let K := ({ gcis } : KB).define
    (K.defs.length, K.gcis.length)
  expect (shape [(a, pq), (pq, a)] == (1, 0)) "definition not found"
  expect (shape [(a, p), (pq, a), (a, q)] == (1, 0)) "definition with a split right side not found"
  expect (shape [(a, p), (pq, a)] == (0, 2)) "a one-sided condition became a definition"
  expect (shape [(pq, a)] == (0, 1)) "an inclusion became a definition"
  expect (shape [(a, pq), (pq, a), (a, b)] == (1, 1)) "an extra inclusion was lost"
  -- Of A ≡ ∃r.B and B ≡ ∃r.A only one can be a definition, and A ≡ ∃r.A cannot
  let ea := Concept.ex "r" a
  let eb := Concept.ex "r" b
  expect (shape [(a, eb), (eb, a), (b, ea), (ea, b)] == (1, 2)) "cyclic definitions accepted"
  expect (shape [(a, ea), (ea, a)] == (0, 2)) "self-referring definition accepted"
  -- A second definition stays a pair of inclusions
  expect (shape [(a, pq), (pq, a), (a, eb), (eb, a)] == (1, 2)) "second definition"

private def pick {α : Type} [Inhabited α] (l : List α) (g : StdGen) : α × StdGen :=
  let (i, g) := randNat g 0 (l.length - 1)
  (l[i]!, g)

private def atoms := ["A", "B", "D", "E", "F"]

private partial def rand (d : Nat) (g : StdGen) : Concept × StdGen := Id.run do
  let (k, g) := randNat g 0 (if d == 0 then 1 else 9)
  let (a, g) := pick atoms g
  if k == 0 then return (.atom a, g)
  if k == 1 then return (.neg (.atom a), g)
  let (c, g) := rand (d - 1) g
  if k ≤ 5 then
    let (e, g) := rand (d - 1) g
    return (if k ≤ 3 then .and c e else .or c e, g)
  let (r, g) := pick ["r", "s", "r-"] g
  return (if k ≤ 7 then .ex r c else if k == 8 then .all r c else .atMost 1 r c, g)

def main (args : List String) : IO Unit := do
  fixed
  IO.println "Definition cases passed: split right sides, extra inclusions, cycles, second definitions."
  let n := (args[0]?.bind String.toNat?).getD 300
  let mut g := mkStdGen ((args[1]?.bind String.toNat?).getD 20)
  let mut (sat, unsat, unk1, unk2, defs) := (0, 0, 0, 0, 0)
  for _ in [0:n] do
    let mut gcis : List (Concept × Concept) := []
    for d in ["D", "E", "F"] do
      let (c, g1) := rand 1 g
      let (both, g2) := randNat g1 0 4
      g := g2
      gcis := if both == 0 then (.atom d, c) :: gcis else (c, .atom d) :: (.atom d, c) :: gcis
    let (l, g1) := rand 1 g
    let (m, g2) := rand 1 g1
    let (c, g3) := rand 2 g2
    g := g3
    let K : KB := { rbox := { inv := [("r", "r-")], incl := [("s", "r")] }, gcis := (l, m) :: gcis }
    let v1 := res (isSatI K c 3000)
    let v2 := res (isSatI K.define c 3000)
    defs := defs + K.define.defs.length
    if v1 == .unknown then unk1 := unk1 + 1
    if v2 == .unknown then unk2 := unk2 + 1
    if v1 != .unknown && v2 != .unknown then
      expect (v1 == v2) s!"verdicts differ on {c}"
      if v1 == .sat then sat := sat + 1 else unsat := unsat + 1
  IO.println s!"Pairs of inclusions vs. definitions, {n} cases, {defs} definitions: both satisfiable {sat}, both unsatisfiable {unsat}, unknown {unk1}/{unk2}"
