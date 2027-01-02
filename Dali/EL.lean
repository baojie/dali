import Dali.Graph
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# EL saturation: one model for a whole EL knowledge base

For a knowledge base built from ⊤, ⊥, names, ⊓, ∃, role inclusions, role chains and transitive
roles, the consequence-based calculus of ELK computes, for every name A, the set S(A) of names that
subsume it, and for every existential restriction the edges it forces. The graph with one node per
satisfiable name, labeled S(A), is the canonical model: A ⊑ B holds exactly when B is in S(A). One
such graph refutes every subsumption that does not hold.

Nothing here is proved. The classifier takes the graph as one more candidate model and gives it to
the checker (`Graph.check`), which accepts it only if it is a model; a mistake here costs speed,
never a wrong answer.
-/

namespace Dali
open Concept

namespace EL

/-- An EL concept: no negation, disjunction, universal or number restriction or data. Nominals
are allowed (v0.58): each is a context of its own, and the checker rejects the model if a nominal
ends up at two nodes -/
def isEL : Concept → Bool
  | .top | .bot | .atom _ | .nom _ => true
  | .and c d => isEL c && isEL d
  | .ex _ c => isEL c
  | _ => false

/-- The inclusions of K, a definition read in both directions -/
def inclusions (K : KB) : List (Concept × Concept) :=
  (K.defs.flatMap fun p => [(.atom p.1, p.2), (p.2, .atom p.1)]) ++ K.gcis

/-- A right side in the fragment: EL, or the negation of EL (disjointness, v0.58) -/
def isELRight : Concept → Bool
  | .neg d => isEL d
  | c => isEL c

/-- The inclusions for the saturation: C ⊑ ¬D becomes C ⊓ D ⊑ ⊥ -/
def satInclusions (K : KB) : List (Concept × Concept) :=
  (inclusions K).map fun p => match p.2 with
    | .neg d => (.and p.1 d, .bot)
    | _ => p

/-- Whether K is in the fragment -/
def applies (K : KB) : Bool :=
  K.rbox.inv.isEmpty && K.rbox.disj.isEmpty && K.rbox.chains.all (·.1.length == 2) &&
  (K.defs.all fun p => isEL p.2) && K.gcis.all fun p => isEL p.1 && isELRight p.2

/-- The axioms in normal form, indexed by the name that triggers them. Names are numbers:
0 is ⊤, 1 is ⊥; `atom` gives the original name of a number, `none` for an introduced one. -/
structure Norm where
  /-- Universal obligations and source-specific witnesses for a model proposal. -/
  allR : Std.HashMap Nat (List (Role × Nat)) := {}
  witnesses : Std.HashMap (Nat × Role × Nat) Nat := {}
  /-- A functional witness is local to the source, never a global identification of fillers. -/
  targets : Std.HashMap (Nat × Role) Nat := {}
  atom : Array (Option String) := #[none, none]
  ids : Std.HashMap String Nat := {}
  /-- the introduced names for complex concepts on a left side and on a right side -/
  lhs : Std.HashMap String Nat := {}
  rhs : Std.HashMap String Nat := {}
  /-- A ⊑ B, indexed by A -/
  sub : Array (List Nat) := #[[], []]
  /-- A ⊓ B ⊑ C, indexed by A and by B, holding (other, C) -/
  conj : Array (List (Nat × Nat)) := #[[], []]
  /-- A ⊑ ∃r.B, indexed by A -/
  exR : Array (List (Role × Nat)) := #[[], []]
  /-- ∃r.A ⊑ B, indexed by A -/
  exL : Array (Std.HashMap Role (List Nat)) := #[{}, {}]
  /-- The names that stand for nominals (v0.58) -/
  noms : Std.HashMap String Nat := {}

abbrev M := StateM Norm

def fresh (a : Option String) : M Nat := modifyGet fun s =>
  (s.atom.size, { s with atom := s.atom.push a, sub := s.sub.push [], conj := s.conj.push [],
                         exR := s.exR.push [], exL := s.exL.push {} })

def named (a : String) : M Nat := do
  match (← get).ids[a]? with
  | some x => return x
  | none =>
    let x ← fresh (some a)
    modify fun s => { s with ids := s.ids.insert a x }
    return x

/-- The name that stands for nominal {a}; it is no class name -/
def nomName (a : String) : M Nat := do
  match (← get).noms[a]? with
  | some x => return x
  | none =>
    let x ← fresh none
    modify fun s => { s with noms := s.noms.insert a x }
    return x

/-- A name that c is subsumed into: c ⊑ it -/
def left : Concept → M Nat
  | .top => pure 0
  | .bot => pure 1
  | .atom a => named a
  | .nom a => nomName a
  | c@(.and d e) => do
    let key := reprStr c
    if let some x := (← get).lhs[key]? then return x
    let a ← left d
    let b ← left e
    let x ← fresh none
    modify fun s => { s with lhs := s.lhs.insert key x
                             conj := (s.conj.modify a ((b, x) :: ·)).modify b ((a, x) :: ·) }
    return x
  | c@(.ex r d) => do
    let key := reprStr c
    if let some x := (← get).lhs[key]? then return x
    let a ← left d
    let x ← fresh none
    modify fun s => { s with lhs := s.lhs.insert key x
                             exL := s.exL.modify a fun m => m.insert r (x :: m.getD r []) }
    return x
  | _ => pure 0

/-- Record a ⊑ c. A filler that is not a name gets an introduced one, subsumed by it. -/
partial def right (a : Nat) : Concept → M Unit
  | .top => pure ()
  | .bot => modify fun s => { s with sub := s.sub.modify a (1 :: ·) }
  | .atom b => do
    let x ← named b
    modify fun s => { s with sub := s.sub.modify a (x :: ·) }
  | .nom b => do
    let x ← nomName b
    modify fun s => { s with sub := s.sub.modify a (x :: ·) }
  | .and c d => do
    right a c
    right a d
  | .all r (.atom b) => do
    let y ← named b
    modify fun s => { s with allR := s.allR.insert a ((r, y) :: s.allR.getD a []) }
  | .ex r d => do
    let b ← match d with
      | .top => pure 0
      | .bot => pure 1
      | .atom b => named b
      | .nom b => nomName b
      | _ => do
        let key := reprStr d
        match (← get).rhs[key]? with
        | some x => pure x
        | none =>
          let x ← fresh none
          modify fun s => { s with rhs := s.rhs.insert key x }
          right x d
          pure x
    modify fun s => { s with exR := s.exR.modify a ((r, b) :: ·) }
  | _ => pure ()

def normalize (K : KB) : Norm :=
  (satInclusions K |>.forM fun p => do right (← left p.1) p.2).run {} |>.2

/-- The closure under construction: S(x), the edges from and to x, and the facts to process -/
structure State where
  S : Array (Std.HashSet Nat)
  succ : Array (Std.HashMap Role (Std.HashSet Nat))
  pred : Array (Std.HashMap Role (Std.HashSet Nat))
  subs : Array (Nat × Nat) := #[]
  edges : Array (Nat × Role × Nat) := #[]
  /-- The nominal names m ≠ x in S(x): x stands for the individual of m and shares its node (v0.60) -/
  nomIn : Array (List Nat) := #[]
  /-- For a nominal name m, the x with m in S(x) -/
  mem : Array (List Nat) := #[]

def State.add (st : State) (x a : Nat) : State :=
  if st.S[x]!.contains a then st else
    { st with S := st.S.modify x (·.insert a), subs := st.subs.push (x, a) }

/-- Add y to the set of r in m. The set is taken out of the map before the insert, so that it is not
shared and is updated in place: `m.insert r ((m.getD r {}).insert y)` copied the whole set on every
edge, quadratic for a node with 10^5 edges of one role (v0.58.3). -/
def addTo (m : Std.HashMap Role (Std.HashSet Nat)) (r : Role) (y : Nat) :
    Std.HashMap Role (Std.HashSet Nat) :=
  let s := m.getD r {}
  let m := m.erase r
  m.insert r (s.insert y)

def State.edge (st : State) (x : Nat) (r : Role) (y : Nat) : State :=
  if (st.succ[x]!.getD r {}).contains y then st else
    { st with succ := st.succ.modify x fun m => addTo m r y
              pred := st.pred.modify y fun m => addTo m r x
              edges := st.edges.push (x, r, y) }

/-- The new subsumer a of x -/
def onSub (N : Norm) (isNom : Array Bool) (st : State) (x a : Nat) : State := Id.run do
  let mut st := st
  -- Nominals (v0.60): x ⊑ {m} makes x and m one individual when x is not empty, so S(x) = S(m).
  -- When x is empty this is more than follows; the model is then wrong and the checker refuses it.
  for m in st.nomIn[x]! do st := st.add m a
  for y in st.mem[x]! do st := st.add y a
  if isNom[a]! && a != x then
    st := { st with nomIn := st.nomIn.modify x (a :: ·), mem := st.mem.modify a (x :: ·) }
    let sx := st.S[x]!
    for b in sx do st := st.add a b
    let sa := st.S[a]!
    for b in sa do st := st.add x b
  for b in N.sub[a]! do st := st.add x b
  for (b, c) in N.conj[a]! do
    if st.S[x]!.contains b then st := st.add x c
  for (r, b) in N.exR[a]! do
    let b := if N.witnesses.isEmpty then b else N.witnesses.getD (x, r, b) b
    let y := if N.targets.isEmpty then b else N.targets.getD (x, r) b
    st := st.edge x r (if y == b || N.sub[y]!.contains b then y else b)
  if !N.exL[a]!.isEmpty then
    for (r, cs) in N.exL[a]! do
      for y in st.pred[x]!.getD r {} do
        for c in cs do st := st.add y c
  if a == 1 then
    for (_, ys) in st.pred[x]! do
      for y in ys do st := st.add y 1
  return st

/-- The new edge x —r→ y. `up` lists the direct super-roles, `chains` the chains r₁ ∘ r₂ ⊑ t. -/
def onEdge (N : Norm) (up : Std.HashMap Role (List Role)) (chains : List (List Role × Role))
    (st : State) (x : Nat) (r : Role) (y : Nat) : State := Id.run do
  let mut st := st
  if st.S[y]!.contains 1 then st := st.add x 1
  for a in st.S[y]! do
    if let some cs := N.exL[a]![r]? then
      for c in cs do st := st.add x c
  for s in up.getD r [] do st := st.edge x s y
  for (rs, t) in chains do
    if let [r₁, r₂] := rs then
      if r₁ == r then
        for z in st.succ[y]!.getD r₂ {} do st := st.edge x t z
      if r₂ == r then
        for w in st.pred[x]!.getD r₁ {} do st := st.edge w t y
  return st

/-- Run the rules to the closure. `fuel` bounds the facts processed. -/
def saturate (N : Norm) (R : RBox) (fuel : Nat := 20000000)
    (functional : Std.HashSet Role := {}) (reject : Bool := false) : Option State := Id.run do
  -- Only the restricted proposal can discard contexts early. Without
  -- nominals no surviving node needs labels from a discarded context.
  let prune := !functional.isEmpty && !reject && N.noms.isEmpty
  let n := N.atom.size
  let up : Std.HashMap Role (List Role) :=
    R.incl.foldl (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) {}
  let inv : Std.HashMap Role (List Role) := R.inv.foldl (fun m (r, s) =>
    let m := m.insert r (s :: m.getD r [])
    m.insert s (r :: m.getD s [])) {}
  let chains := R.chains ++ R.trans.map fun t => ([t, t], t)
  let isNom := N.noms.fold (fun v _ x => v.set! x true) (Array.replicate n false)
  let mut st : State :=
    { S := Array.replicate n {}, succ := Array.replicate n {}, pred := Array.replicate n {},
      nomIn := Array.replicate n [], mem := Array.replicate n [] }
  for x in [0:n] do st := (st.add x x).add x 0
  let mut i := 0
  let mut j := 0
  for _ in [0:fuel] do
    -- Both queues retain processed facts. Each entry needs one iteration,
    -- and returning the closure needs one more to observe empty queues.
    if st.subs.size + st.edges.size >= fuel then return none
    if h : i < st.subs.size then
      let (x, a) := st.subs[i]
      i := i + 1
      if !prune || a == 1 || !st.S[x]!.contains 1 then st := onSub N isNom st x a
    else if h : j < st.edges.size then
      let (x, r, y) := st.edges[j]
      j := j + 1
      if prune && st.S[x]!.contains 1 then continue
      if functional.contains r && (st.succ[x]!.getD r {}).size > 1 then
        -- A collision rejects this proposal only. Another interpretation
        -- may identify the two targets.
        if reject && x != 1 && !(st.succ[x]!.getD r {}).contains 1 then return none
        if !reject then
          st := st.add x 1
          if prune then continue
      st := onEdge N up chains st x r y
      -- A reversed edge can start a chain or satisfy an existential on the left.
      for s in inv.getD r [] do st := st.edge y s x
    else return some st
  return none

/-- Rebuild with a shared witness for the fillers required at each source.
Reuse contexts by their seed set, so cycles need not introduce fresh nodes forever.
The bound limits speculative work. Failure leaves the restricted proposal available. -/
private def merged? (N : Norm) (R : RBox) (roles : Std.HashSet Role) :
    Option (Norm × State) := Id.run do
  -- Redirecting an existential cannot also redirect an incoming inverse edge.
  if R.inv.any (fun (r, s) => roles.contains r || roles.contains s) then return none
  let mut N := N
  let mut cache : Std.HashMap (List Nat) Nat := {}
  let mut below : Std.HashMap Role (List Role) := {}
  for r in R.incl.foldl (fun (rs : Std.HashSet Role) p => rs.insert p.1) {} do
    for s in upF R r do
      if roles.contains s then below := below.insert s (r :: below.getD s [])
  let base := N.atom.size
  for round in [:6] do
    let some st := saturate N R | return none
    let mut changed := false
    for x in [:st.S.size] do
      if st.S[x]!.contains 1 then continue
      for (r, ys) in st.succ[x]! do
        if ys.size < 2 || !roles.contains r then continue
        let mut labels : Std.HashSet Nat := {}
        for y in ys do
          if y < base then labels := labels.insert y
          else for a in N.sub[y]! do labels := labels.insert a
        let seeds := labels.toList.mergeSort
        let mut z := 0
        if let some y := cache[seeds]? then z := y
        else
          let (y, next) := (fresh none).run N
          N := { next with sub := next.sub.set! y seeds }
          cache := cache.insert seeds y
          z := y
        let mut targets := N.targets.insert (x, r) z
        for q in below.getD r [] do
          if st.succ[x]!.contains q then targets := targets.insert (x, q) z
        N := { N with targets }
        changed := true
    if !changed then return if round == 0 then none else some (N, st)
  return none

/-- For a demand x ⊑ ∃r.B, add the fillers of all applicable ∀r.A to
this witness only. Reuse equal sets of seeds across sources. With no role
axioms every edge comes from such a demand. Rebuild to propagate new labels. -/
private def universal? (N : Norm) (R : RBox) : Option (Norm × State) := Id.run do
  let mut N := N
  let mut cache : Std.HashMap (List Nat) Nat := {}
  let base := N.atom.size
  for round in [:6] do
    let some st := saturate N R | return none
    let mut changed := false
    for x in [:st.S.size] do
      if st.S[x]!.contains 1 || st.succ[x]!.isEmpty then continue
      let mut obligations : Std.HashMap Role (List Nat) := {}
      for a in st.S[x]! do
        for (r, e) in N.allR.getD a [] do
          if st.succ[x]!.contains r then
            obligations := obligations.insert r (e :: obligations.getD r [])
      if obligations.isEmpty then continue
      for a in st.S[x]! do
        for (r, b) in N.exR[a]! do
          let some es := obligations[r]? | continue
          let key := (x, r, b)
          let y := N.witnesses.getD key b
          -- A second axiom can request the same witness in this pass.
          if y >= st.S.size || es.all (st.S[y]!.contains ·) then continue
          let seeds := ((if y == b then [b] else N.sub[y]!) ++ es).mergeSort.eraseReps
          let mut z := 0
          if let some v := cache[seeds]? then z := v
          else
            if N.atom.size >= 3 * base then return none
            let (v, next) := (fresh none).run N
            N := { next with sub := next.sub.set! v seeds }
            cache := cache.insert seeds v
            z := v
          N := { N with witnesses := N.witnesses.insert key z }
          changed := true
    if !changed then return if round == 0 then none else some (N, st)
  return none

/-- A node for ⊤ and each surviving context, labeled with the original names
among its subsumers. In hybrid mode a missing node proves nothing. -/
private def buildModel? (K : KB) (functional : Std.HashSet Role := {}) (merge := false) (reject := false) :
    Option Graph := Id.run do
  let N := normalize K
  let some (N, st) := (if !N.allR.isEmpty then universal? N K.rbox
    else if merge then merged? N K.rbox functional
    else (saturate N K.rbox (functional := functional) (reject := reject)).map (N, ·)) | return none
  if st.S[0]!.contains 1 then return none
  let n := N.atom.size
  -- x shares the node of the least nominal name in S(x), if there is one (v0.60)
  let isNom := N.noms.fold (fun v _ x => v.set! x true) (Array.replicate n false)
  let rep := fun x => match (if isNom[x]! then x :: st.nomIn[x]! else st.nomIn[x]!) with
    | [] => x
    | m :: ms => ms.foldl min m
  let mut node : Array Nat := Array.replicate n 0
  let mut labels : Array (List String) := #[]
  for x in [0:n] do
    -- 1 is ⊥ itself, so it and every unsatisfiable name are left out
    if st.S[x]!.contains 1 || rep x != x then continue
    node := node.set! x labels.size
    labels := labels.push <| st.S[x]!.fold (init := []) fun l a =>
      match N.atom[a]! with | some s => s :: l | none => l
  for x in [0:n] do
    if !st.S[x]!.contains 1 && rep x != x then node := node.set! x node[rep x]!
  let edges := st.edges.foldl (init := []) fun es (x, r, y) =>
    if st.S[x]!.contains 1 || st.S[y]!.contains 1 then es else (node[x]!, r, node[y]!) :: es
  -- Several names may now denote the same node. Keep one copy of each edge
  -- and omit super-roles already supplied by the graph's role closure.
  let edges := if N.noms.isEmpty then edges else Id.run do
    let mut seen : Std.HashSet (Nat × Role × Nat) := {}
    let mut up : Std.HashMap Role (List Role) := {}
    let mut kept := []
    for (x, r, y) in edges.reverse do
      if seen.contains (x, r, y) then continue
      kept := (x, r, y) :: kept
      if !up.contains r then up := up.insert r (upF K.rbox r)
      for s in up.getD r [] do seen := seen.insert (x, s, y)
    return kept
  -- A nominal denotes the node of its own name; an unsatisfiable nominal makes K inconsistent
  let mut noms : List (String × Nat) := []
  for (a, x) in N.noms.toList do
    if st.S[x]!.contains 1 then return none
    noms := (a, node[x]!) :: noms
  return some { labels, edges, noms }

/-- The canonical model proposal for an EL knowledge base. -/
def model? (K : KB) : Option Graph :=
  if applies K then buildModel? K else none

/-- Add universal restrictions with named fillers on a role box without
edge-generating axioms. The whole TBox must still accept the graph. -/
def universalModel? (K : KB) : Option Graph := Id.run do
  let R := K.rbox
  if !R.inv.isEmpty || !R.incl.isEmpty || !R.trans.isEmpty || !R.chains.isEmpty then return none
  let incs := inclusions K
  if !incs.any (fun p => match p.2 with | .all _ (.atom _) => true | _ => false) then return none
  let gcis := incs.filter fun (c, d) => isEL c && (isELRight d || match d with
    | .all _ (.atom _) => true
    | _ => false)
  return buildModel? { K with gcis, defs := [] }

private def positive : Concept → Bool
  | .atom _ | .top => true
  | .and a b => positive a && positive b
  | .ex _ c => positive c
  | _ => false

/-- A model proposal for DL classification. Keep the EL inclusions even if the
role box or other inclusions are outside the fragment. The merge attempt handles
global functionality. The restricted attempt excludes contexts that trigger
unsupported right sides. Every proposal must pass the same whole-KB check. -/
def hybrid? (K : KB) (restrict : Bool) (merge := false) : Option Graph :=
  let incs := inclusions K
  if restrict && !incs.any (fun p => isEL p.1 && !isELRight p.2) then none else
  let gcis := incs.filterMap fun (c, d) =>
    if !isEL c then none
    else if isELRight d then some (c, d)
    else if !restrict then none
    else match d with
      | .atMost 1 _ .top => none
      | .all r _ | .atMost _ r _ => some (.and c (.ex r .top), .bot)
      | _ => some (c, .bot)
  -- In a positive projection with no nominals, distinct non-bottom
  -- contexts remain distinct nodes. A functional collision is permanent.
  let reject := !restrict && !merge && !K.rbox.inv.isEmpty && !K.rbox.trans.isEmpty &&
    gcis.all (fun p => positive p.1 && positive p.2)
  let functional : Std.HashSet Role := if !restrict && !merge && !reject then {} else
    incs.foldl (fun f p => match p with
      | (a, .atMost 1 r .top) => if restrict || a == .top then f.insert r else f
      | _ => f) {}
  if merge && functional.isEmpty then none else
  buildModel? { K with gcis, defs := [] } functional merge reject

end EL

end Dali
