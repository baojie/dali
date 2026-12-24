import Dali.Entail

/-! Data values (v0.15): fixed cases, forged steps, model checks, random literal sets, and random KBs
over three data values compared with the same KBs over three distinct individuals.
Usage: dalidatatest [CASES] [SEED] -/
open Dali

private def expect (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private inductive Ans | sat | unsat | unknown deriving BEq

private def ans {K c} : KVerdict K c → Ans
  | .sat .. => .sat
  | .unsat _ => .unsat
  | .unknown _ => .unknown

private def n (k : Int) : Value := .num k
private def is (v : Value) : Concept := .data (.value v)

private def fixed : IO Unit := do
  let int := Concept.data .int
  let small := Concept.and int (.and (.data (.ge false 0)) (.data (.le false 2)))
  expect (ans (isSatI {} (.atLeast 3 "p" small)) == .sat) "three small integers"
  expect (ans (isSatI {} (.atLeast 4 "p" small)) == .unsat) "four small integers"
  expect (ans (isSatI {} (.and (.ex "p" (is (n 1))) (.and (.ex "q" (is (n 1)))
    (.and (.all "p" (.atom "A")) (.all "q" (.neg (.atom "A"))))))) == .unsat) "one element per value"
  expect (ans (isSatI {} (.and (.ex "p" (is (n 1))) (.and (.ex "p" (is (n 2))) (.atMost 1 "p" .top)))) == .unsat)
    "different values are different elements"
  expect (ans (isSatI {} (.and int (.data .plain))) == .unsat) "integers are not strings"
  expect (ans (isSatI {} (.and (.data .dec) (.neg int))) == .sat) "a decimal that is not an integer"
  expect (ans (isSatI {} (.and (.data .num) (.neg (.data .dec)))) == .sat) "a rational that is not decimal"
  expect (ans (isSatI {} (.and (.neg int) (.neg (.data .any)))) == .sat) "an object"
  -- Forged steps
  let g : CG := { facts := [(0, .neg int), (0, .neg (.data .any)), (1, is (n 1)), (2, is (n 2))], edges := [], size := 3 }
  let bad := fun a => match exec {} {} g a with | .bad => true | _ => false
  expect (bad (.clashData 0 [(false, .int), (false, .any)])) "clash without a positive literal"
  expect (bad (.clashData 1 [(true, .value (n 1))])) "consistent literals accepted"
  expect (bad (.clashData 1 [(true, .value (n 1)), (false, .int)])) "missing literal accepted"
  expect (bad (.valMerge 1 2 (n 1))) "different values merged"
  -- Counting (v0.26): three booleans do not exist, two do
  let bools := Concept.and (.data (.sort "boolean")) (.and (.data (.dge "boolean" 0)) (.data (.dle "boolean" 1)))
  let h : CG := { facts := [(0, .atLeast 3 "p" bools), (0, .atLeast 2 "q" bools)], edges := [], size := 1 }
  expect (match exec {} {} h (.clashFew 0 3 "p" bools []) with | .clash => true | _ => false) "three booleans"
  expect (match exec {} {} h (.clashFew 0 2 "q" bools []) with | .bad => true | _ => false) "two booleans refuted"
  expect (match exec {} {} h (.clashFew 0 3 "p" .top [bools]) with | .bad => true | _ => false) "∀ missing"
  -- Model checker, direct (two nodes) and indexed (nine)
  for k in [2, 9] do
    let m : Graph := { labels := Array.replicate k [], edges := [], vals := [(1, n 1)] }
    let one : KB := { gcis := [(.top, .or (.neg (.data .any)) (is (n 1)))] }
    expect (m.check one) "valid model rejected"
    expect (!{ m with vals := [(1, n 2)] }.check one) "wrong value accepted"
    expect (!{ m with vals := [(0, n 1), (1, n 1)] }.check one) "shared value accepted"

private def pick {α : Type} [Inhabited α] (l : List α) (g : StdGen) : α × StdGen :=
  let (i, g) := randNat g 0 (l.length - 1)
  (l[i]!, g)

private def half : Rat := mkRat 1 2

private def atoms : List DAtom :=
  [.any, .num, .dec, .int, .le false 0, .le true 1, .le false half, .ge false 0, .ge true 0, .ge true half,
   .ge false 1, .sort "boolean", .dle "boolean" 1, .dge "boolean" 0, .dge "boolean" 1, .text, .plain,
   .value (n 0), .value (n 1), .value (.num half), .value (.disc "boolean" 1), .value (.text "a" ""),
   .value (.text "a" "en"), .time, .zoned, .tle false 0, .tle true 1, .tge false 0, .tge true 0, .tge false 1,
   .value (.time 0 .none), .value (.time 0 (.offset 60))]

/-- Every set must be refuted or have a value; the proofs promise only that it is never both -/
private def literals (cases : Nat) (g : StdGen) : IO StdGen := do
  let mut g := g
  let mut (yes, no) := (0, 0)
  for _ in [0:cases] do
    let (k, g1) := randNat g 1 6
    g := g1
    let mut ls := []
    for _ in [0:k] do
      let (a, g1) := pick atoms g
      let (b, g2) := pick [true, true, false] g1
      g := g2
      ls := (b, a) :: ls
    match refute ls, candidates ls 1 with
    | true, [] => no := no + 1
    | false, _ :: _ => yes := yes + 1
    | true, _ => throw (IO.userError s!"refuted literals have a value: {repr ls}")
    | false, [] => throw (IO.userError s!"undecided literals: {repr ls}")
  IO.println s!"Literal sets, {cases} cases: with a value {yes}, refuted {no}"
  return g

private def lit (s : String) : Re := s.toList.foldr (fun c r => Re.mkSeq (.cls [(c.toNat, c.toNat)]) r) .eps
private def ab : Re := .cls [(97, 98)]

/-- Texts with patterns (v0.26): the same promise as `literals`, on atoms of their own -/
private def patterns (cases : Nat) (g : StdGen) : IO Unit := do
  let atoms : List DAtom := [.text, .plain, .value (.text "a" ""), .value (.text "ab" "en"),
    .pat false (Re.encode <| .rep (lit "a") 1 none), .pat false (Re.encode <| .alt (lit "b") (lit "ab")), .pat false (Re.encode <| .rep ab 0 (some 1)),
    .pat false (Re.encode <| .rep ab 2 (some 2)), .pat false (Re.encode <| .seq (.rep ab 0 none) (lit "b")), .pat true (Re.encode <| lit "en"),
    .pat true (Re.encode <| .seq (lit "en") (.rep (.cls [(45, 45)]) 0 (some 1))), .pat true (Re.encode <| .rep ab 1 none), .int]
  let mut g := g
  let mut (yes, no) := (0, 0)
  for _ in [0:cases] do
    let (k, g1) := randNat g 1 5
    g := g1
    let mut ls := []
    for _ in [0:k] do
      let (a, g1) := pick atoms g
      let (b, g2) := pick [true, true, false] g1
      g := g2
      -- A negative text value is not compared with the patterns: when they fix both the
      -- characters and the language tag, the answer can be unknown
      ls := (b || a matches .value _, a) :: ls
    match refute ls, candidates ls 1 with
    | true, [] => no := no + 1
    | false, _ :: _ => yes := yes + 1
    | true, _ => throw (IO.userError s!"refuted literals have a value: {repr ls}")
    | false, [] => throw (IO.userError s!"undecided literals: {repr ls}")
  IO.println s!"Pattern sets, {cases} cases: with a value {yes}, refuted {no}"
  -- The kernel can check a refutation
  expect (refute [(true, .pat false (Re.encode <| .rep (lit "a") 1 none)), (true, .pat false (Re.encode <| .rep ab 2 (some 2))),
    (false, .pat false (Re.encode <| .rep (lit "a") 2 (some 2)))]) "a+ and two letters, not aa"

/-- A random data range over 0, 1, 2, and the values that belong to it -/
private def range (g : StdGen) : Concept × List Nat × StdGen :=
  let (k, g) := randNat g 0 2
  let (j, g) := randNat g 0 4
  let all := [0, 1, 2]
  match j with
  | 0 => (.data (.le false k), all.filter (· ≤ k), g)
  | 1 => (.data (.ge true k), all.filter (· > k), g)
  | 2 => (is (n k), [k], g)
  | 3 => (.neg (is (n k)), all.filter (· != k), g)
  | _ => (.data .int, all, g)

private def name (k : Nat) : Concept := .nom s!"v{k}"
private def oneOf (l : List Nat) : Concept := (l.map name).foldr .or .bot

private partial def rand (d : Nat) (g : StdGen) : Concept × Concept × StdGen := Id.run do
  let (k, g) := randNat g 0 (if d == 0 then 5 else 9)
  let (r, g) := pick ["p", "q"] g
  let (a, g) := pick ["A", "B"] g
  let (m, g) := randNat g 1 3
  let (c, l, g) := range g
  if k == 0 then return (.atom a, .atom a, g)
  if k == 1 then return (.neg (.atom a), .neg (.atom a), g)
  if k == 2 then return (.ex r c, .ex r (oneOf l), g)
  if k == 3 then return (.all r c, .all r (oneOf l), g)
  if k == 4 then return (.atLeast m r c, .atLeast m r (oneOf l), g)
  if k == 5 then return (.atMost (m - 1) r c, .atMost (m - 1) r (oneOf l), g)
  let (c1, d1, g) := rand (d - 1) g
  if k == 6 then return (.ex "r" c1, .ex "r" d1, g)
  let (c2, d2, g) := rand (d - 1) g
  return (if k == 7 then (.or c1 c2, .or d1 d2, g) else (.and c1 c2, .and d1 d2, g))

private def compare (title : String) (cases : Nat) (g : StdGen) (box : RBox) : IO StdGen := do
  let small := Concept.and (.data .int) (.and (.data (.ge false 0)) (.data (.le false 2)))
  let vals := oneOf [0, 1, 2]
  let typing := fun (v : Concept) => [(Concept.top, Concept.all "p" v), (.top, .all "q" v), (.top, .all "r" (.neg v))]
  let k1 : KB := { rbox := box, gcis := typing small }
  let k2 : KB := { rbox := box, gcis := typing vals ++
    [(name 0, .neg (name 1)), (name 0, .neg (name 2)), (name 1, .neg (name 2))] }
  let mut g := g
  let mut (sat, unsat, unk1, unk2) := (0, 0, 0, 0)
  for _ in [0:cases] do
    let (l, l', g1) := rand 1 g
    let (m, m', g2) := rand 1 g1
    let (c, c', g3) := rand 3 g2
    g := g3
    let obj := fun (x v : Concept) => Concept.and x (.neg v)
    let v1 := ans (isSatI { k1 with gcis := k1.gcis ++ [(obj l small, m)] } (obj c small) 3000)
    let v2 := ans (isSatI { k2 with gcis := k2.gcis ++ [(obj l' vals, m')] } (obj c' vals) 3000)
    if v1 == .unknown then unk1 := unk1 + 1
    if v2 == .unknown then unk2 := unk2 + 1
    if v1 != .unknown && v2 != .unknown then
      expect (v1 == v2) s!"{title}: verdicts differ on {l} ⊑ {m}, {c}"
      if v1 == .sat then sat := sat + 1 else unsat := unsat + 1
  IO.println s!"{title}, {cases} cases: both satisfiable {sat}, both unsatisfiable {unsat}, unknown {unk1}/{unk2}"
  return g

def main (args : List String) : IO Unit := do
  fixed
  IO.println "Data cases passed: both certificates, forged steps, model checks."
  let cases := (args[0]?.bind String.toNat?).getD 1000
  let g := mkStdGen ((args[1]?.bind String.toNat?).getD 15)
  let g ← literals (10 * cases) g
  let g ← compare "Data values vs. individuals" cases g {}
  let g ← compare "Data values vs. individuals, p ⊑ q" cases g { incl := [("p", "q")] }
  let _ ← compare "Data values vs. individuals, p and q disjoint" cases g { disj := [("p", "q")] }
  -- A generator of its own, so the counts above stay comparable with earlier versions
  patterns (10 * cases) (mkStdGen ((args[1]?.bind String.toNat?).getD 15 + 1))
