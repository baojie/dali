import Dali
open Dali

/-! Adversarial checks of the certificate boundary and a nonchronological jump. -/

/-- `findStep` with a comparison of its view with one built from scratch (v0.22) -/
private def compared (K : KB) (T : TB) (X : FCtx) (s : FState × Bool) (g : CG) : Act × (FState × Bool) :=
  let (a, st) := findStep K T X s.1 g
  let v := g.view !K.rbox.chains.isEmpty
  let ok := st.view == v && st.pw == g.hasAtMost && st.twice == g.nomTwice v
  -- A wrong view stops the search, so the test sees an unknown
  (if ok && s.2 then a else .clash g.size .bot, st, ok && s.2)

/-- A finder without memory -/
private def plain (find : CG → Act) : Unit → CG → Act × Unit := fun _ g => (find g, ())

private def a : Concept := .atom "A"
private def b : Concept := .atom "B"
private def c : Concept := .atom "C"
private def d : Concept := .atom "D"
private def kb : KB := {}
private def tb : TB := kb.absorb
private def graph : CG :=
  { facts := [(0, .or a b), (0, .or c d), (0, .neg c), (0, .neg d)]
    edges := [], size := 1 }

private def pick (g : CG) : Act :=
  if g.has 0 c then .clash 0 c
  else if g.has 0 d then .clash 0 d
  else if !(g.has 0 a || g.has 0 b) then .br 0 a b
  else .br 0 c d

private def nodes : Refutation → Nat
  | .close _ => 1
  | .step _ _ p => 1 + nodes p
  | .split _ p q => 1 + nodes p + nodes q

private def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

/-- The view stays right through new nodes, blocking, merges, role edges and backtracking -/
private def views : IO Unit := do
  let a := Concept.atom "A"
  let b := Concept.atom "B"
  let o := Concept.nom "o"
  let K : KB := {
    rbox := { inv := [("r", "s")], trans := ["t"], incl := [("r", "t")] }
    gcis := [(a, .or (.ex "r" a) (.ex "r" b)), (b, .atLeast 2 "r" .top), (b, .ex "s" (.or a o)),
      (.top, .atMost 3 "r" .top), (o, .or (.self "r") (.all "t" b))] }
  for K in [K, { K with rbox := { K.rbox with chains := [(["r", "r"], "u")] } }] do
    let P := K.prep
    for c in [a, b, .and a o, .and b (.all "t" (.neg a)), .and a (.all "r" .bot), .and o (.all "t" (.neg b))] do
      let g := CG.init K P.T c
      let plain := searchJumpWith {} K P.T (findStep K P.T (P.X.withRoles K.rbox c)) (fun s _ _ => s) 1500 {} g [] []
      let test := searchJumpWith {} K P.T (compared K P.T (P.X.withRoles K.rbox c)) (fun s _ _ => s) 1500 ({}, true) g [] []
      require (match plain, test with
        | .unsat .., .unsat .. | .sat _, .sat _ | .unknown, .unknown => true
        | _, _ => false) s!"the updated view differs for {c}"
      if c matches .atom "A" then
        require (match test with | .unknown => false | _ => true) "view test ran out of fuel"

def main : IO Unit := do
  match searchJump kb tb pick 20 graph [] [] with
  | .unsat p ds =>
    require (nodes p == 3) "unrelated outer branch was retained"
    require ds.isEmpty "closed branches escaped in dependency set"
    require (p.check kb tb graph) "rebuilt refutation did not check"
  | _ => throw (IO.userError "independent contradiction was missed")
  for options in [{ semantic := true : SearchOptions }, { cache := true : SearchOptions }] do
    match searchJumpWith options kb tb (plain pick) (fun s _ _ => s) 20 () graph [] [] with
    | .unsat p _ => require (p.check kb tb graph) "experimental refutation failed replay"
    | _ => throw (IO.userError "experimental search missed contradiction")
  let cacheGraph := { graph with neq := [(0, 0)] }
  let cachePick := fun (g : CG) =>
    if g.has 0 a then Act.clashNeq 0
    else if g.has 0 (.neg a) then .done else .choose 0 a
  -- Deliberately conservative metadata forces the cache path instead of a direct jump.
  let cacheLabels : Labels := [(.neq 0 0, [20])]
  match searchJumpWith { cache := true } kb tb (plain cachePick) (fun s _ _ => s) 20 () cacheGraph cacheLabels [] with
  | .unsat p _ => require (p.check kb tb cacheGraph) "cached refutation did not check"
  | _ => throw (IO.userError "closed refutation was not reused on the right")
  require (match searchJump kb tb cachePick 20 cacheGraph cacheLabels [] with
    | .sat _ => true | _ => false) "cache fixture did not reach the uncached right branch"
  require (match run kb tb pick 20 graph with | .unsat => true | _ => false)
    "chronological reference did not refute the same graph"
  require (!(Refutation.close (.clash 0 a)).check kb tb graph)
    "checker accepted a forged clash"
  let forged := Refutation.split (.br 0 a b) (.close (.clash 0 a)) (.close (.clash 0 b))
  require (!forged.check kb tb graph) "checker accepted unrefuted alternatives"
  let incomplete := Refutation.step (.br 0 a b) 1 (.close (.clash 0 c))
  require (!incomplete.check kb tb graph) "checker accepted one child for a split"
  require (match runJump kb tb (plain fun _ => .clash 0 a) () 20 graph with
    | .unknown => true | _ => false) "invalid action did not yield unknown"
  -- Only the splits of a refutation are remembered, up to the limits (v0.23)
  let two := Refutation.split (.br 0 a c) (.step (.add 0 a (.andL c)) 1 (.close (.clash 0 a)))
    (.split (.brR 1 c a) (.close (.clash 0 a)) (.close (.clash 0 a)))
  require (Refutation.splits 100 16 [two] [] == [(1, .or c a), (0, .or a c)]) "conflict disjunctions"
  require ((Refutation.splits 100 1 [two] []).length == 1 && (Refutation.splits 1 16 [two] []).length ≤ 1)
    "limits of the walk over a refutation"
  -- Late rebuilding keeps the skipped split until the root (v0.22)
  match searchJumpWith { late := true } kb tb (plain pick) (fun s _ _ => s) 20 () graph [] [] with
  | .unsat p _ => match p.rebuild kb tb graph with
    | some p => require (p.check kb tb graph) "late rebuilding gave an invalid proof"
    | none => throw (IO.userError "late rebuilding failed")
  | _ => throw (IO.userError "late rebuilding lost the refutation")
  require (match runJump kb tb (plain pick) () 20 graph true with | .unsat => true | _ => false)
    "late rebuilding did not reach the checker"
  require (match runJump kb tb (plain pick) () 0 graph with | .unknown => true | _ => false)
    "zero fuel did not yield unknown"
  -- The right-first split needs its disjunction, and takes the right side first (v0.18)
  let orGraph : CG := { facts := [(0, .or a c)], edges := [], size := 1 }
  require (match exec kb tb orGraph (.brR 0 c a) with | .bad => true | _ => false) "forged split accepted"
  require (match exec kb tb orGraph (.brR 0 a c) with | .two g h => g.has 0 c && h.has 0 a | _ => false)
    "wrong order of the right-first split"
  let mergeGraph : CG :=
    { facts := [(0, c), (0, .neg c), (1, c)], edges := [], size := 2 }
  let mergePick := fun (g : CG) =>
    if g.dead.contains 1 then Act.clash 0 c
    else if g.isNeq 0 1 then .done else .merge 0 1
  -- The right branch deliberately stops: the independent left clash must bypass it.
  match searchJump kb tb mergePick 20 mergeGraph [] [] with
  | .unsat p _ =>
    require (nodes p == 1 && p.check kb tb mergeGraph)
      "duplicate merge facts lost their independent dependencies"
  | _ => throw (IO.userError "unrelated merge decision prevented a valid jump")
  let allocationGraph : CG :=
    { facts := [(0, .ex "r" c), (0, .all "r" (.neg c))], edges := [], size := 1 }
  let allocationProof : Refutation :=
    .step (.new 0 "s" a) 1
      (.step (.new 0 "r" c) 2
        (.step (.add 2 (.neg c) (.allF 0 "r" "r")) 3 (.close (.clash 2 c))))
  require (allocationProof.check kb tb (allocationGraph.add 0 (.ex "s" a)))
    "allocation fixture was not a valid refutation before the jump"
  match allocationProof.rebuild kb tb allocationGraph with
  | some p =>
    require (nodes p == 3 && p.check kb tb allocationGraph)
      "rebuilding failed to renumber nodes after a skipped allocation"
  | none => throw (IO.userError "independent refutation lost after skipped allocation")
  let (vocabKB, declared, _) := KRSS.readTBox "(define-concept A (and B C))"
  let tree := KRSS.readTree "(TOP NIL (B C)) (A (B C) (BOTTOM)) (BOTTOM (A) NIL)"
  let names := (declared ++ KRSS.treeNames tree).eraseDups
  let hierarchy := classify vocabKB names
  let idxA := (hierarchy.idx "A").getD 0
  let parents := (hierarchy.parents idxA).map (hierarchy.names[·]!)
  require (parents.length == 2 && parents.contains "B" && parents.contains "C")
    "classification omitted names found only in parent/child lists"
  views
  IO.println "Backjump tests: independent split removed; forged certificates rejected; fuel and invalid actions checked."
