import ALC
open ALC

/-! Randomized tests: random concepts and random knowledge bases from a linear congruential generator -/

structure Rng where s : Nat

def Rng.next (g : Rng) (m : Nat) : Nat × Rng :=
  let s := (g.s * 6364136223846793005 + 1442695040888963407) % 2^64
  ((s / 65536) % m, ⟨s⟩)

def atoms : List String := ["A", "B", "C"]
def roles : List String := ["r", "s"]

def randConcept : Nat → Rng → Concept × Rng
  | 0, g =>
    let (k, g) := g.next 4
    let (a, g) := g.next 3
    (match k with | 0 => .neg (.atom atoms[a]!) | _ => .atom atoms[a]!, g)
  | d+1, g =>
    let (k, g) := g.next 7
    match k with
    | 0 => let (c, g) := randConcept d g; (.neg c, g)
    | 1 | 2 => let (c, g) := randConcept d g; let (e, g) := randConcept d g; (.and c e, g)
    | 3 => let (c, g) := randConcept d g; let (e, g) := randConcept d g; (.or c e, g)
    | 4 | 5 =>
      let (r, g) := g.next 2; let (c, g) := randConcept d g; (.ex roles[r]! c, g)
    | _ => let (r, g) := g.next 2; let (c, g) := randConcept d g; (.all roles[r]! c, g)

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

def main : IO Unit := do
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
