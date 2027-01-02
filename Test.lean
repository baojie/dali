import Dali
open Dali

/-! Randomized tests: random concepts and random knowledge bases from a linear congruential generator -/

structure Rng where s : Nat

def Rng.next (g : Rng) (m : Nat) : Nat × Rng :=
  let s := (g.s * 6364136223846793005 + 1442695040888963407) % 2^64
  ((s / 65536) % m, ⟨s⟩)

def atoms : List String := ["A", "B", "C"]
def roles : List String := ["r", "s", "r⁻", "s⁻"]

def randConceptN (nr : Nat) : Nat → Rng → Concept × Rng
  | 0, g =>
    let (k, g) := g.next 4
    let (a, g) := g.next 3
    (match k with | 0 => .neg (.atom atoms[a]!) | _ => .atom atoms[a]!, g)
  | d+1, g =>
    let (k, g) := g.next 7
    match k with
    | 0 => let (c, g) := randConceptN nr d g; (.neg c, g)
    | 1 | 2 => let (c, g) := randConceptN nr d g; let (e, g) := randConceptN nr d g; (.and c e, g)
    | 3 => let (c, g) := randConceptN nr d g; let (e, g) := randConceptN nr d g; (.or c e, g)
    | 4 | 5 =>
      let (r, g) := g.next nr; let (c, g) := randConceptN nr d g; (.ex roles[r]! c, g)
    | _ => let (r, g) := g.next nr; let (c, g) := randConceptN nr d g; (.all roles[r]! c, g)

def randConcept := randConceptN 2

def randKB (g : Rng) : KB × Rng :=
  let (c1, g) := randConcept 1 g
  let (d1, g) := randConcept 2 g
  let (a, g) := g.next 3
  let (d2, g) := randConcept 2 g
  let (h, g) := g.next 2
  let (t, g) := g.next 2
  ({ gcis := [(c1, d1), (.atom atoms[a]!, d2)],
     rbox := { incl := if h == 0 then [("r", "s")] else [],
               trans := if t == 0 then ["s"] else [] } }, g)

/-- Random knowledge base with inverse roles: r⁻ and s⁻ are the inverses of r and s; r ⊑ s and
Trans(s) are added at random -/
def randKBI (g : Rng) : KB × Rng :=
  let (c1, g) := randConceptN 4 1 g
  let (d1, g) := randConceptN 4 2 g
  let (a, g) := g.next 3
  let (d2, g) := randConceptN 4 2 g
  let (h, g) := g.next 2
  let (t, g) := g.next 2
  ({ gcis := [(c1, d1), (.atom atoms[a]!, d2)],
     rbox := { incl := if h == 0 then [("r", "s")] else [],
               trans := if t == 0 then ["s"] else [],
               inv := [("r", "r⁻"), ("s", "s⁻")] } }, g)

/-- On simple roles (r, r⁻: no transitive subroles), rewrite ∃r.C as ≥1 r.C and ∀r.C as ≤0 r.¬C;
the semantics is unchanged. SHIQ allows number restrictions only on simple roles; s may be
transitive, so it is left alone. -/
def toQ : Concept → Concept
  | .neg c => .neg (toQ c)
  | .and c d => .and (toQ c) (toQ d)
  | .or c d => .or (toQ c) (toQ d)
  | .ex r c => if r.startsWith "r" then .atLeast 1 r (toQ c) else .ex r (toQ c)
  | .all r c => if r.startsWith "r" then .atMost 0 r (.neg (toQ c)) else .all r (toQ c)
  | .atLeast n r c => .atLeast n r (toQ c)
  | .atMost n r c => .atMost n r (toQ c)
  | c => c

def kbToQ (K : KB) : KB := { K with gcis := K.gcis.map fun (c, d) => (toQ c, toQ d) }

/-- Random concept with number restrictions: n in ≥n and ≤n ranges over 0, 1, 2, used only on the
simple roles r and r⁻ -/
def randConceptQ : Nat → Rng → Concept × Rng
  | 0, g => randConceptN 4 0 g
  | d+1, g =>
    let (k, g) := g.next 9
    match k with
    | 7 =>
      let (n, g) := g.next 3; let (r, g) := g.next 2; let (c, g) := randConceptQ d g
      (.atLeast (n+1) (["r", "r⁻"])[r]! c, g)
    | 8 =>
      let (n, g) := g.next 2; let (r, g) := g.next 2; let (c, g) := randConceptQ d g
      (.atMost n (["r", "r⁻"])[r]! c, g)
    | 0 => let (c, g) := randConceptQ d g; (.neg c, g)
    | 1 | 2 => let (c, g) := randConceptQ d g; let (e, g) := randConceptQ d g; (.and c e, g)
    | 3 => let (c, g) := randConceptQ d g; let (e, g) := randConceptQ d g; (.or c e, g)
    | 4 | 5 => let (r, g) := g.next 4; let (c, g) := randConceptQ d g; (.ex roles[r]! c, g)
    | _ => let (r, g) := g.next 4; let (c, g) := randConceptQ d g; (.all roles[r]! c, g)

/-- Random knowledge base with number restrictions: randomly adds one axiom A ⊑ ≤1 r.⊤ or
A ⊑ ≤1 r⁻.⊤ -/
def randKBQ (g : Rng) : KB × Rng :=
  let (K, g) := randKBI g
  let (r, g) := g.next 2
  let (a, g) := g.next 3
  let (b, g) := g.next 2
  let extra := if b == 0 then [(.atom atoms[a]!, .atMost 1 (["r", "r⁻"])[r]! .top)] else []
  ({ K with gcis := K.gcis ++ extra }, g)

/-- Random concept with nominals: leaves may be {a} or {b} -/
def randConceptO : Nat → Rng → Concept × Rng
  | 0, g =>
    let (k, g) := g.next 6
    match k with
    | 0 => (.nom "a", g)
    | 1 => (.nom "b", g)
    | 2 => (.neg (.nom "a"), g)
    | _ => randConceptN 4 0 g
  | d+1, g =>
    let (k, g) := g.next 8
    match k with
    | 0 => let (c, g) := randConceptO d g; (.neg c, g)
    | 1 | 2 => let (c, g) := randConceptO d g; let (e, g) := randConceptO d g; (.and c e, g)
    | 3 => let (c, g) := randConceptO d g; let (e, g) := randConceptO d g; (.or c e, g)
    | 4 => let (r, g) := g.next 4; let (c, g) := randConceptO d g; (.ex roles[r]! c, g)
    | 5 => let (r, g) := g.next 4; let (c, g) := randConceptO d g; (.all roles[r]! c, g)
    | 6 => let (n, g) := g.next 2; let (r, g) := g.next 2; let (c, g) := randConceptO d g
           (.atMost n (["r", "r⁻"])[r]! c, g)
    | _ => let (n, g) := g.next 2; let (r, g) := g.next 2; let (c, g) := randConceptO d g
           (.atLeast (n+1) (["r", "r⁻"])[r]! c, g)

def verdict {K c} : KVerdict K c → Option Bool
  | .sat .. => some true | .unsat _ => some false | _ => none

/-- Inverse edges can complete chains. A functional role can require a
shared witness even though the two EL contexts were constructed separately. -/
def hybridTests : IO Unit := do
  let inv : KB :=
    { gcis := [(.atom "A", .ex "r" (.atom "B"))],
      rbox := { inv := [("r", "s")], chains := [(["r", "s"], "t")] } }
  let some g := EL.hybrid? inv false | throw (IO.userError "missing inverse proposal")
  unless Graph.checkLocal inv g && g.edges.any (fun e => e.2.1 == "t") do
    throw (IO.userError "inverse chain missing")
  let k : KB := { gcis := [(.top, .atMost 1 "r" .top),
    (.atom "A", .ex "r" (.atom "B")), (.atom "A", .ex "r" (.atom "C")),
    (.atom "D", .atom "E")] }
  let some first := EL.hybrid? k false | throw (IO.userError "missing first proposal")
  let some second := EL.hybrid? k true | throw (IO.userError "missing restricted proposal")
  if Graph.checkLocal k first || !Graph.checkLocal k second ||
      second.labels.any (·.contains "A") || !second.labels.any (·.contains "D") then
    throw (IO.userError "functional role filter")
  let some shared := EL.hybrid? k false true | throw (IO.userError "missing shared witness")
  unless Graph.checkLocal k shared && shared.labels.any (·.contains "A") &&
      shared.labels.any (fun l => l.contains "B" && l.contains "C") &&
      shared.labels.any (fun l => l.contains "B" && !l.contains "C") do
    throw (IO.userError "functional witness escaped its source")
  let subroles : KB :=
    { gcis := [(.top, .atMost 1 "r" .top),
    (.atom "A", .ex "s" (.atom "B")), (.atom "A", .ex "t" (.atom "C")),
    (.and (.atom "B") (.atom "C"), .atom "D"), (.atom "D", .ex "r" (.atom "B"))],
      rbox := { incl := [("s", "r"), ("t", "r")] } }
  let some g := EL.hybrid? subroles false true | throw (IO.userError "missing subrole proposal")
  unless Graph.checkLocal subroles g && g.labels.any (·.contains "A") &&
      g.labels.any (fun l => l.contains "B" && l.contains "C" && l.contains "D") do
    throw (IO.userError "functional super-role did not propagate the joint label")
  let h := classify k ["A", "B", "C", "D", "E"]
  unless h.unk.isEmpty && !h.unsat[2]! && h.has 5 6 && !h.has 2 3 do
    throw (IO.userError "functional witness changed the hierarchy")

/-- Cross a digit boundary, include an isolated name and check both directions
of every pair. An omitted filler must not validate the compact proposal. -/
def compactTests : IO Unit := do
  let names := (List.range 35).map fun i => s!"A{i}"
  let k : KB := { gcis := [(.atom "A0", .ex "r" (.atom "A32"))],
                  rbox := { inv := [("r", "r")], trans := ["r"] } }
  let (h, ms) := classifyCore k names
  unless h.unk.isEmpty && h.stats.satTests == 1 && h.stats.subTests == 0 &&
      ms.size == 1 && (ms[0]?.map fun m => m.g.n) == some 36 do
    throw (IO.userError "expected one compact witness")
  for i in [0:h.names.size] do
    for j in [0:h.names.size] do
      unless h.has i j == (i == j || i == 1 || j == 0) do
        throw (IO.userError s!"unexpected compact relation {i} {j}")
  let fallback := classify k ["A0"]
  unless fallback.unk.isEmpty && !fallback.unsat[2]! && !fallback.has 0 2 do
    throw (IO.userError "missing filler broke fallback")

/-- Keep axiom numbers across skipped existentials. The two witnesses must
handle both directions and leave unrelated names incomparable. -/
def inverseWitnessTests : IO Unit := do
  let a := Concept.atom "A"
  let b := Concept.atom "B"
  let c := Concept.atom "C"
  let d := Concept.atom "D"
  let k : KB := { gcis := [(a, .ex "r" d), (a, b), (b, .ex "s" d), (b, c), (d, .ex "r" a)],
                  rbox := { inv := [("r", "s")], trans := ["r", "s"] } }
  let (h, ms) := classifyCore k ["A", "B", "C", "D"]
  unless h.unk.isEmpty && h.stats.cert > 0 && h.stats.subTests == 0 &&
      (ms[0]?.map fun m => m.g.n) == some 7 && h.has 2 3 && h.has 3 4 && h.has 2 4 &&
      !h.has 4 2 && !h.has 2 5 && !h.has 5 2 && !h.has 0 4 do
    throw (IO.userError "incorrect inverse witness hierarchy")

def universalTests : IO Unit := do
  let a := Concept.atom "A"
  let b := Concept.atom "B"
  let c := Concept.atom "C"
  let d := Concept.atom "D"
  let e := Concept.atom "E"
  let k : KB := { gcis := [(a, .ex "r" b), (a, .all "r" c), (.ex "r" (.and b c), d),
    (e, .ex "r" b), (a, .atom "F"), (.atom "F", .ex "r" b)] }
  let some g := EL.universalModel? k | throw (IO.userError "missing universal proposal")
  unless Graph.checkLocal k g && g.labels.any (fun l => l.contains "A" && l.contains "D") &&
      g.labels.any (fun l => l.contains "E" && !l.contains "D") do
    throw (IO.userError "universal obligation escaped its source")
  for gcis in [k.gcis, k.gcis.reverse] do
    let kb := { k with gcis }
    let some cert := ELBuild.build kb [a] | throw (IO.userError "no certificate")
    let some fs := ELCert.check kb cert.steps | throw (IO.userError "bad universal certificate")
    unless fs.contains (a, d) do throw (IO.userError "missing universal consequence")
  for rhs in [(e, Concept.all "r" c), (a, Concept.all "s" c)] do
    let bad : KB := { gcis := [(a, .ex "r" b), rhs] }
    if (ELCert.check bad #[.ax 0, .ax 1, .exAll 0 1]).isSome then
      throw (IO.userError "incompatible universal premises")

/-- Rebuilding all statuses after a local update must agree with a fresh view. -/
def refreshTests : IO Unit := do
  let m : Blocking := { chains := true }
  let g : CG :=
    { size := 6, facts := [], edges := [], dead := [1, 1],
      roots := [3, 3], tree := [(0, 1), (1, 2), (1, 3), (3, 4)] }
  let s := FState.refresh {} g m {}
  let next := { g with edges := [(0, "r", 0)] }
  let actual := (FState.refresh { s with last := .selfEdge 0 "r" } next m {}).view.st
  unless actual == (next.view m).st && actual[1]! == .gone &&
      actual[2]! == .gone && actual[3]! == .live do
    throw (IO.userError "refresh changed a blocking status")

  let flat : CG := { size := 2, facts := [(0, .all "r" .top)], edges := [] }
  let first := FState.refresh {} flat m {}
  let c := Concept.all "s" .bot
  let next := flat.add 0 c
  let updated := FState.refresh { first with last := .add 0 c (.lazy .top) } next m {}
  unless updated.univ == (FState.refresh {} next m {}).univ &&
      updated.univ[0]! == [.all "r" .top, c] && updated.view.st == (next.view m).st do
    throw (IO.userError "incremental universal index differs from a rebuild")

  -- A forced merge retires a node and creates the second leg of a path.
  let R : RBox := { chains := [(["r", "s"], "t")] }
  let g : CG :=
    { size := 4, facts := [(1, .nom "a"), (2, .nom "a")],
      edges := [(0, "r", 1), (2, "s", 3)] }
  let s := FState.refresh { size := 4, awake := Array.replicate 4 true } g m R
  let g' := g.mergeInto 1 2
  let u := FState.refresh { s with paths := {}, last := .nomMerge 1 2 "a" } g' m R
  let v := g'.view m
  unless u.view.adj == v.adj && u.view.st == v.st && u.view.lab == v.lab &&
      u.paths.contains 0 && u.expand.contains 1 do
    throw (IO.userError "missed path after a forced merge")
  let h : CG := { size := 4, facts := [], edges := [(0, "r", 1)] }
  let t := FState.refresh { size := 4, awake := Array.replicate 4 true } h m R
  let h' := { h with edges := (1, "s", 2) :: h.edges }
  let w := FState.refresh { t with paths := {}, last := .nomLink 1 "s" 2 "a" } h' m R
  unless w.paths.toList == [0, 1, 2] do
    throw (IO.userError "unexpected pending starts for a two-edge chain")

def abstractionTests : IO Unit := do
  let a := Concept.atom "A"
  let b := Concept.atom "B"
  let facts := (List.range Abstract.minIndividuals).map fun i =>
    (Concept.nom (toString i), if i % 2 == 0 then a else b)
  let k : KB := { gcis := (.nom "0", .ex "r" (.data (.value (.text "x" "")))) :: facts }
  let some w := Abstract.checked? k 0 | throw (IO.userError "one object rejected")
  unless w.full.n == 2 && w.full.vals.length == 1 do
    throw (IO.userError "literal merged with its subject")
  let disjoint : KB := { gcis := (a, .neg b) :: facts }
  let some w := Abstract.checked? disjoint 0 | throw (IO.userError "representatives rejected")
  unless w.full.nomOf "0" != w.full.nomOf "1" && w.full.nomOf "0" == w.full.nomOf "2" do
    throw (IO.userError "wrong representative assignment")
  let clash := { disjoint with gcis := (.nom "0", b) :: disjoint.gcis }
  if (Abstract.checked? clash 0).isSome then throw (IO.userError "accepted conflicting assertions")

/-- Discard a bad context, propagate its absence and retain independent names. -/
def collisionTests : IO Unit := do
  let a := Concept.atom "A"
  let b := Concept.atom "B"
  let c := Concept.atom "C"
  let k : KB := {
    rbox := { inv := [("r", "s")], trans := ["t"] },
    gcis := [(.top, .atMost 1 "r" .top), (a, .ex "r" b), (a, .ex "r" c),
      (.atom "D", .ex "t" a), (.and b c, .atom "E")] }
  if (EL.hybrid? k false).isSome then throw (IO.userError "functional collision overlooked")
  let some g := EL.hybrid? k true | throw (IO.userError "no restricted model")
  unless Graph.checkLocal k g && g.labels.any (·.contains "B") &&
      !g.labels.any (fun l => l.contains "A" || l.contains "D") do
    throw (IO.userError "invalid restricted model")

def literalTests : IO Unit := do
  let data := fun s => Concept.ex "p" (.data (.value (.text s "")))
  let facts := (List.range Abstract.minIndividuals).map fun i =>
    (Concept.nom (toString i), data (toString (i % 2)))
  let k : KB := { gcis := [(.top, .atMost 1 "p" .top), (.top, .all "p" (.data .any)),
    (.ex "p" .top, .atom "Subject")] ++ facts }
  let some w := Abstract.checked? k 0 | throw (IO.userError "no literal model")
  unless w.full.vals.length == 2 && w.full.nomOf "0" != w.full.nomOf "1" do
    throw (IO.userError "functional literals lost")
  let bad := { w.full with vals := w.full.vals ++ w.full.vals }
  if Graph.checkLocal k bad then throw (IO.userError "duplicate literal accepted")
  let wrong := { k with gcis := (.nom "0", data "third") :: k.gcis }
  if Graph.checkLocal wrong w.full then throw (IO.userError "incorrect literal accepted")

def main : IO Unit := do
  literalTests
  collisionTests
  abstractionTests
  refreshTests
  hybridTests
  compactTests
  inverseWitnessTests
  universalTests
  let out ← IO.getStdout
  let mut t ← IO.monoMsNow
  -- 1. Empty knowledge base: old vs. new reasoner
  let mut g : Rng := ⟨20261218⟩
  let mut agree := 0
  let mut disagree := 0
  let mut unk := 0
  for _ in [0:3000] do
    let (c, g') := randConcept 6 g
    g := g'
    let old := match isSat c with | .sat .. => some true | .unsat _ => some false | _ => none
    let new := match isSatK {} c with | .sat .. => some true | .unsat _ => some false | _ => none
    match old, new with
    | some a, some b => if a == b then agree := agree + 1 else disagree := disagree + 1
    | _, _ => unk := unk + 1
  IO.println s!"Empty KB, 3000 random concepts (depth 6): old and new agree {agree}, disagree {disagree}, one side unknown {unk}"
  out.putStrLn s!"  (took {(← IO.monoMsNow) - t} ms)"; out.flush; t ← IO.monoMsNow
  -- 2. Random knowledge bases: general GCIs + absorption + role hierarchy + transitivity
  let mut sat := 0
  let mut unsat := 0
  let mut unknownFuel := 0
  let mut unknownCheck := 0
  let mut maxNodes := 0
  for _ in [0:3000] do
    let (K, g') := randKB g
    let (c, g'') := randConcept 4 g'
    g := g''
    match isSatK K c 20000 with
    | .sat m _ _ => sat := sat + 1; maxNodes := max maxNodes m.n
    | .unsat _ => unsat := unsat + 1
    | .unknown w => if w.startsWith "out of fuel" then unknownFuel := unknownFuel + 1 else unknownCheck := unknownCheck + 1
  IO.println s!"Random KBs (2 GCIs, random r ⊑ s and Trans(s)), 3000 random concepts (depth 4):"
  IO.println s!"  satisfiable (all models passed the check) {sat}, unsatisfiable (with proof) {unsat}, out of fuel {unknownFuel}, model failed the check {unknownCheck}; largest model {maxNodes} nodes"

  out.putStrLn s!"  (took {(← IO.monoMsNow) - t} ms)"; out.flush; t ← IO.monoMsNow
  -- 3. New engine (v0.3, completion graph) vs. v0.2: random knowledge bases without inverse roles
  agree := 0; disagree := 0; unk := 0
  for _ in [0:3000] do
    let (K, g') := randKB g
    let (c, g'') := randConcept 4 g'
    g := g''
    match verdict (isSatK K c 20000), verdict (isSatI K c 20000) with
    | some a, some b => if a == b then agree := agree + 1 else disagree := disagree + 1
    | _, _ => unk := unk + 1
  IO.println s!"v0.3 vs. v0.2, 3000 random SH KBs: agree {agree}, disagree {disagree}, one side unknown {unk}"
  out.putStrLn s!"  (took {(← IO.monoMsNow) - t} ms)"; out.flush; t ← IO.monoMsNow
  -- 4. Random knowledge bases with inverse roles
  sat := 0; unsat := 0; unknownFuel := 0; unknownCheck := 0; maxNodes := 0
  for _ in [0:3000] do
    let (K, g') := randKBI g
    let (c, g'') := randConceptN 4 4 g'
    g := g''
    match isSatI K c 20000 with
    | .sat m _ _ => sat := sat + 1; maxNodes := max maxNodes m.n
    | .unsat _ => unsat := unsat + 1
    | .unknown w =>
      if w.startsWith "out of fuel" then unknownFuel := unknownFuel + 1 else unknownCheck := unknownCheck + 1
  IO.println s!"Random SHI KBs (r⁻, s⁻ inverses, 2 GCIs, random r ⊑ s and Trans(s)), 3000 random concepts (depth 4):"
  IO.println s!"  satisfiable (all models passed the check) {sat}, unsatisfiable (with proof) {unsat}, out of fuel {unknownFuel}, model failed the check {unknownCheck}; largest model {maxNodes} nodes"
  out.putStrLn s!"  (took {(← IO.monoMsNow) - t} ms)"; out.flush; t ← IO.monoMsNow
  -- 5. Number restrictions (v0.4): rewriting ∃/∀ as ≥1/≤0 should not change the verdict
  agree := 0; disagree := 0; unk := 0
  for _ in [0:3000] do
    let (K, g') := randKBI g
    let (c, g'') := randConceptN 4 4 g'
    g := g''
    match verdict (isSatI K c 20000), verdict (isSatI (kbToQ K) (toQ c) 20000) with
    | some a, some b => if a == b then agree := agree + 1 else disagree := disagree + 1
    | _, _ => unk := unk + 1
  IO.println s!"∃/∀ vs. ≥1/≤0 on simple roles, 3000 random SHI KBs: agree {agree}, disagree {disagree}, one side unknown {unk}"
  out.putStrLn s!"  (took {(← IO.monoMsNow) - t} ms)"; out.flush; t ← IO.monoMsNow
  -- 6. Random knowledge bases and concepts with number restrictions
  sat := 0; unsat := 0; unknownFuel := 0; unknownCheck := 0; maxNodes := 0
  for _ in [0:3000] do
    let (K, g') := randKBQ g
    let (c, g'') := randConceptQ 3 g'
    g := g''
    match isSatI K c 20000 with
    | .sat m _ _ => sat := sat + 1; maxNodes := max maxNodes m.n
    | .unsat _ => unsat := unsat + 1
    | .unknown w =>
      if w.startsWith "out of fuel" then unknownFuel := unknownFuel + 1 else unknownCheck := unknownCheck + 1
  IO.println s!"Random SHIQ KBs (plus a random A ⊑ ≤1 r.⊤ or ≤1 r⁻.⊤), 3000 random concepts with ≥n, ≤n (depth 3):"
  IO.println s!"  satisfiable (all models passed the check) {sat}, unsatisfiable (with proof) {unsat}, out of fuel {unknownFuel}, model failed the check {unknownCheck}; largest model {maxNodes} nodes"
  out.putStrLn s!"  (took {(← IO.monoMsNow) - t} ms)"; out.flush; t ← IO.monoMsNow
  -- 7. Nominals (v0.5): for a KB without individuals, adding a : C, b : D, (a, b) : r keeps it
  -- consistent iff C ⊓ ∃r.D is satisfiable
  agree := 0; disagree := 0; unk := 0
  for _ in [0:3000] do
    let (K, g1) := randKBI g
    let (c, g2) := randConceptN 4 3 g1
    let (d, g3) := randConceptN 4 3 g2
    let (r, g4) := g3.next 4
    g := g4
    let K' := ((K.inst "a" c).inst "b" d).rel "a" roles[r]! "b"
    match verdict (isSatI K' .top 20000), verdict (isSatI K (.and c (.ex roles[r]! d)) 20000) with
    | some x, some y => if x == y then agree := agree + 1 else disagree := disagree + 1
    | _, _ => unk := unk + 1
  IO.println s!"ABox check (a : C, b : D, (a, b) : r consistent ⇔ C ⊓ ∃r.D satisfiable), 3000 random SHI KBs: agree {agree}, disagree {disagree}, one side unknown {unk}"
  out.putStrLn s!"  (took {(← IO.monoMsNow) - t} ms)"; out.flush; t ← IO.monoMsNow
  -- 8. Random concepts with nominals and number restrictions
  sat := 0; unsat := 0; unknownFuel := 0; unknownCheck := 0; maxNodes := 0
  for _ in [0:3000] do
    let (K, g1) := randKBQ g
    let (c, g2) := randConceptO 3 g1
    let (e, g3) := randConceptN 4 1 g2
    g := g3
    match isSatI (K.inst "b" e) c 20000 with
    | .sat m _ _ => sat := sat + 1; maxNodes := max maxNodes m.n
    | .unsat _ => unsat := unsat + 1
    | .unknown w =>
      if w.startsWith "out of fuel" then unknownFuel := unknownFuel + 1 else unknownCheck := unknownCheck + 1
  IO.println s!"Random SHOIQ (SHIQ KB plus b : E), 3000 random concepts with nominals, ≥n, ≤n (depth 3):"
  IO.println s!"  satisfiable (all models passed the check) {sat}, unsatisfiable (with proof) {unsat}, out of fuel {unknownFuel}, model failed the check {unknownCheck}; largest model {maxNodes} nodes"
  out.putStrLn s!"  (took {(← IO.monoMsNow) - t} ms)"; out.flush
  -- 9. Without inverse roles any earlier node can block (v0.24). An inverse of an unused role brings
  -- the older blocking back and must not change the verdict
  t ← IO.monoMsNow
  sat := 0; unsat := 0; disagree := 0; unk := 0; let mut unk' := 0
  for _ in [0:3000] do
    let (K, g1) := randKBQ g
    let (c, g2) := randConceptO 3 g1
    let (e, g3) := randConceptN 4 1 g2
    g := g3
    let K := K.inst "b" e
    let v (inv : List (Role × Role)) := verdict (isSatI { K with rbox := { K.rbox with inv } } c 20000)
    match v [], v [("unused", "unused⁻")] with
    | some x, some y => if x != y then disagree := disagree + 1 else if x then sat := sat + 1 else unsat := unsat + 1
    | x, y => if x.isNone then unk := unk + 1
              if y.isNone then unk' := unk' + 1
  IO.println s!"Blocking by any node vs. by ancestors, 3000 random SHOQ KBs: both satisfiable {sat}, both unsatisfiable {unsat}, disagree {disagree}, unknown {unk}/{unk'}"
  if disagree != 0 then throw (IO.userError "blocking changed a verdict")
  out.putStrLn s!"  (took {(← IO.monoMsNow) - t} ms)"; out.flush

-- The order of transitive superroles determines the first propagation action.
#guard
  let K : KB := { rbox := {
    incl := [("r", "a"), ("r", "b")],
    trans := ["b", "other", "a"], inv := [("a", "ai"), ("b", "bi")] } }
  let X := FCtx.make K K.absorb true
  let r := "r"
  X.ttab[slot r.hash X.ttab.size]!.lookup r == some (["b", "a"], ["ai", "bi"])

-- A nested union gives two checked models separating A from either endpoint.
#guard
  let K : KB := { defs := [("A", .or (.atom "B") (.or (.atom "C") (.atom "D")))] }
  let ms := unionModels K #["A", "B", "C", "D"]
  let separates := fun (s : String) => ms.any fun m =>
    m.g.labels.any fun l => l.contains "A" && !l.contains s
  ms.size == 2 && separates "B" && separates "D"

-- Three initial facts and one final iteration to observe completion.
#guard (EL.saturate {} {} 3).isNone && (EL.saturate {} {} 4).isSome

-- A cyclic existential with an inverse can fold back to its root.
#guard
  let K : KB := { gcis := [(.atom "A", .ex "r" (.atom "A"))], rbox := { inv := [("r", "s")] } }
  let P := K.prep
  match isSatI K (.atom "A") 32 (P := { P with X := { P.X with foldInv := true } }) with
  | .sat g _ _ => g.n == 1
  | _ => false
