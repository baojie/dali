import Dali.SHI
import Dali.Told
import Dali.Split
import Dali.EL
import Dali.Local
import Dali.ELBuild
import Dali.Abstract
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Classification (v0.7)

Classifying a TBox means computing, for every concept name, its equivalent names and its direct
superclasses. Every edge of the computed hierarchy is certified:

- **A ⊑ B** comes from `isSubI`, i.e. with a proof of `K.Sub A B`;
- **A ⋢ B** comes from a model checked against the KB (`CModel`) with a node where A holds and B
  does not (`CModel.refute`).

The checked models come for free: the satisfiability test of each name returns one, and each
failed subsumption test returns a counter-model. A model refutes every pair (A, B) with A true
and B false at some node, so most pairs never need a subsumption test of their own. This is the
cheap half of "model merging" in Pellet and FaCT++; unlike there, it needs no completeness
argument, because the models are real models of the KB.
-/

namespace Dali
open Concept

/-- A finite graph that the checker accepted as a model of K -/
structure CModel (K : KB) where
  g : Graph
  ok : Graph.check K g = true

def CModel.of? (K : KB) (g : Graph) : Option (CModel K) :=
  if h : Graph.check K g = true then some ⟨g, h⟩ else none

/-- `CModel.of?` with the axioms read through the index of the knowledge base (v0.45); as for
`Graph.verdictI`, the kernel keeps the plain definition -/
unsafe def CModel.ofIFast (K : KB) (ix : Graph.RelIdx K) (g : Graph) : Option (CModel K) :=
  if optOff "index" then CModel.of? K g else
  if h : Graph.checkIdx K ix g = true then some ⟨g, Graph.checkIdx_sound K ix g h⟩ else none

@[implemented_by CModel.ofIFast]
def CModel.ofI? (K : KB) (_ix : Graph.RelIdx K) (g : Graph) : Option (CModel K) := CModel.of? K g

/-- A checked model with a node where c holds and d does not refutes K ⊨ c ⊑ d -/
theorem CModel.refute {K : KB} (m : CModel K) {c d : Concept} {i : Nat} (hi : i < m.g.n)
    (hc : m.g.holds K.rbox c i = true) (hd : m.g.holds K.rbox d i = false) : ¬ K.Sub c d := by
  intro hs
  have := hs _ (Graph.check_sound K m.g m.ok) ⟨i, hi⟩ ((Graph.holds_iff _ _ c ⟨i, hi⟩).1 hc)
  rw [← Graph.holds_iff] at this
  rw [this] at hd
  exact Bool.noConfusion hd

/-- What is known about one pair of names -/
inductive Rel (K : KB) (c d : Concept) where
  | sub (h : K.Sub c d)
  | notSub (h : ¬ K.Sub c d)
  | unknown

structure Stats where
  satHits : Nat := 0
  told : Nat := 0
  merged : Nat := 0
  satTests : Nat := 0
  subTests : Nat := 0
  models : Nat := 0
  unknown : Nat := 0
  /-- Answers found from the pre-model (v0.38) -/
  pre : Nat := 0
  /-- Unsatisfiable tests proved from the TBox alone (v0.42) -/
  tbox : Nat := 0
  /-- Groups of names tested together from the pre-model (v0.48) -/
  groups : Nat := 0
  /-- Answers from the checked EL certificate (v0.57) -/
  cert : Nat := 0
  deriving Repr

/-- The result of classification. `sup i` holds the j with names[i] ⊑ names[j] proved, for a
satisfiable names[i] (read it through `has`); `unsat i` whether names[i] was proved unsatisfiable;
`unk` lists names or pairs left undecided. -/
structure Hier where
  names : Array String
  sup : Array (Std.HashSet Nat)
  unsat : Array Bool
  unk : List String
  stats : Stats

def nameConcept (a : String) : Concept :=
  if a == "TOP" then .top else if a == "BOTTOM" then .bot else .atom a

/-- The positions of each name in `names`, to read a node's labels without testing every name. -/
def nameIndex (names : Array String) : Std.HashMap String (List Nat) := Id.run do
  let mut idx : Std.HashMap String (List Nat) := {}
  for a in [0:names.size] do
    idx := idx.insert names[a]! (a :: idx.getD names[a]! [])
  return idx

/-- Candidate superclasses of one name (v0.40): not yet tested, all names, or the names listed in `lst`
(ascending, so membership is a binary search; a row costs its entries, not one byte per name). -/
inductive CRow where
  | untested
  | full
  | part (lst : Array Nat)
  deriving Inhabited

namespace CRow

def mem : CRow → Nat → Bool
  | .untested, _ => false
  | .full, _ => true
  | .part lst, b => (lst.binSearch b (· < ·)).isSome

def count (n : Nat) : CRow → Nat
  | .untested => 0
  | .full => n
  | .part lst => lst.size

/-- Keep only the entries true in `tv`; `hot` lists those, ascending -/
def meet (tv : ByteArray) (hot : Array Nat) : CRow → CRow
  | .untested => .untested
  | .full => .part hot
  | .part lst =>
    if lst.all fun b => tv.get! b != 0 then .part lst
    else .part (lst.filter fun b => tv.get! b != 0)

end CRow

/-- Refine the candidate superclasses with one checked model: at every node, a name true there can
only be subsumed by names true there. Returns, for each name, the names still possible.
The names true at a node are read off its labels through `idx` (`nameIndex`), the same as testing
`holds (nameConcept a)` for each name: ⊤ holds, ⊥ does not, an atom holds when it is a label. -/
def refine {K : KB} (names : Array String) (idx : Std.HashMap String (List Nat)) (m : CModel K)
    (cand : Array CRow) : Array CRow := Id.run do
  let mut cand := cand
  let n := names.size
  -- one table for all nodes, cleared after each node
  let mut tv := ByteArray.mk (Array.replicate n (0 : UInt8))
  for i in [0:m.g.n] do
    let mut hot : Array Nat := #[0]
    tv := tv.set! 0 1
    for l in m.g.lab i do
      for a in idx.getD l [] do
        if 2 ≤ a && tv.get! a == 0 then
          tv := tv.set! a 1
          hot := hot.push a
    hot := hot.qsort (· < ·)
    -- cand[a] := cand[a] ∧ tv, for the names a true here; a row visits only its remaining entries
    for a in hot do
      cand := cand.modify a (·.meet tv hot)
    for a in hot do
      tv := tv.set! a 0
  return cand

/-- The certified relations behind `refine`: a model with a node where A holds and B does not -/
def refuteWith {K : KB} (m : CModel K) (c d : Concept) : Option (PLift (¬ K.Sub c d)) :=
  (List.range m.g.n).findSome? fun i =>
    if hi : i < m.g.n then
      if hc : m.g.holds K.rbox c i = true then
        if hd : m.g.holds K.rbox d i = false then some ⟨m.refute hi hc hd⟩ else none
      else none
    else none

/-- Any node of a previously checked graph can answer a later satisfiability query. -/
def CModel.witness {K : KB} (m : CModel K) (c : Concept) : Option (KVerdict K c) :=
  (List.finRange m.g.n).findSome? fun i =>
    if h : m.g.holds K.rbox c i.val = true then
      some (.sat m.g i.val ⟨_, Graph.check_sound K m.g m.ok, i,
        (Graph.holds_iff _ _ c i).1 h⟩)
    else none

/-- Overlay two small models at their roots. Retain positive labels from both,
try the second model's assignment for the disputed name, and recompute defined
names. The result must pass both the full checker and the counterexample test. -/
def mergeWitness {K : KB} (a b : CModel K) (c d : Concept) : Option (CModel K) := do
  guard (0 < a.g.n && 0 < b.g.n && a.g.n + b.g.n ≤ 16)
  guard (a.g.holds K.rbox c 0 && !b.g.holds K.rbox d 0)
  let rename := fun j => if j == 0 then 0 else a.g.n + j - 1
  let edges := a.g.edges ++ b.g.edges.map fun (i, r, j) => (rename i, r, rename j)
  let root := ((a.g.lab 0).filter fun x => Concept.atom x != d) ++ b.g.lab 0
  let labels := (a.g.labels.set! 0 root.eraseDups) ++ b.g.labels.extract 1 b.g.n
  let noms := a.g.noms ++ b.g.noms.map fun (o, j) => (o, rename j)
  let g : Graph := { labels, edges, noms }
  let m ← CModel.of? K (fixDefs K.rbox K.defs (K.defs.length + 1) (transClose K.rbox g.n g))
  let _ ← refuteWith m c d
  return m

/-- The list cut into pieces of k (the last may be shorter); fuel is the length -/
def chunksOf (k : Nat) (l : List α) : List (List α) :=
  go l.length l
where
  go : Nat → List α → List (List α)
    | 0, _ => []
    | _, [] => []
    | f + 1, l => l.take (max k 1) :: go f (l.drop (max k 1))

/-- `f ()` with the microseconds it took. The clock is read in IO around `IO.lazyPure`, so the
compiler cannot move the work out of the measured span. Only the compiled code reads the clock; it
chooses between group and single tests and never changes an answer. The kernel sees 0. -/
unsafe def timedFast {β : Type} (f : Unit → β) : β × Nat :=
  match unsafeIO (do
      let t0 ← IO.monoNanosNow
      let r ← IO.lazyPure f
      let t1 ← IO.monoNanosNow
      return (r, (t1 - t0) / 1000)) with
  | .ok p => p
  | .error _ => (f (), 0)

@[implemented_by timedFast]
def timed {β : Type} (f : Unit → β) : β × Nat := (f (), 0)

/-- Progress lines on stderr with `DALI_ON=trace` (roadmap L0): phase boundaries, progress and slow
tests. The caller stamps the lines with the wall clock. It changes no answer. -/
def trace {β : Type} (on : Bool) (msg : Unit → String) (x : β) : β :=
  if on then dbgTrace s!"trace: {msg ()}" fun _ => x else x

/-- Group tests also without a pre-model -/
def groupAll : Bool := true

/-- Names per group test -/
def groupSize : Nat := 32

/-- The checked model behind g. With `valueless` only a model without data values counts, the
condition under which a model of a TBox with data ranges refutes in K (`KB.not_sub_of_valueless`) -/
def usable (K : KB) (P : Prep K) (valueless : Bool) (g : Graph) : Option (CModel K) :=
  if valueless && !g.vals.isEmpty then none else CModel.ofI? K P.rel g

/-- Group testing of satisfiability (v0.48): search one graph for a whole group of names, one new
node each. A graph that passes the checker shows every name in its labels satisfiable; a group whose
search fails (an unsatisfiable name, nominals that do not allow the names together, fuel) is split in
two, and single names are left to the test of their own. -/
def groupModels (K : KB) (P : Prep K) (pre : CG) (fuel : Nat) (valueless : Bool := false) :
    Nat → List String → Array (CModel K) → Array (CModel K)
  | 0, _, acc => acc
  | d + 1, ns, acc =>
    if ns.length < 2 then acc else
    let split := fun (_ : Unit) =>
      let h := ns.length / 2
      groupModels K P pre fuel valueless d (ns.drop h) (groupModels K P pre fuel valueless d (ns.take h) acc)
    match satGroupFrom K (ns.map nameConcept) fuel P pre with
    | some g => match usable K P valueless g with
      | some m => acc.push m
      | none => split ()
    | none => split ()

/-- Diagnose a rejected candidate only when tracing. Check the original axioms,
including both directions of definitions. -/
private def failedInclusion (K : KB) (g : Graph) : String := Id.run do
  let rows := Graph.adjacency K.rbox g
  let sets := Graph.labSets g
  let roles := Graph.roleRows rows g.n
  let values := Graph.valTable g
  let named := Graph.namedIn (Graph.labelIndex g)
  for (c, d) in EL.inclusions K do
    if !Graph.inclLocal g sets rows roles named c d values then
      return s!"{repr c} ⊑ {repr d}"
  let adj := Graph.relatedIn rows (Graph.hubMaps g.n rows)
  for (rs, t) in K.rbox.chains ++ K.rbox.trans.map (fun r => ([r, r], r)) do
    if !Graph.chainOK g roles adj rs t then return s!"chain {rs} ⊑ {t}"
  return "other role or graph constraints"

/-- Separate names by their base-32 digits. Each position gives a partition, so for
any two distinct names some node carries the first and omits the second. The empty
node separates top from every name. Put the common witness last, both to refine
small rows first and to visit it first in the reverse successor index. -/
private def compactModel (K : KB) (names : Array String) : Option (CModel K) := Id.run do
  if !K.defs.isEmpty then return none
  let (.atom _, .ex r (.atom _)) :: _ := K.gcis | return none
  unless K.gcis.all (fun
      | (.atom _, .ex s (.atom _)) => r == s
      | _ => false) do return none
  let atoms := names.extract 2 names.size
  let mut labels : Array (List String) := #[[]]
  let mut stride := 1
  while stride < atoms.size do
    let width := min 32 ((atoms.size + stride - 1) / stride)
    let mut groups := Array.replicate width ([] : List String)
    for i in [0:atoms.size] do
      groups := groups.modify (i / stride % width) (atoms[i]! :: ·)
    labels := labels ++ groups
    stride := stride * width
  labels := labels.push atoms.toList
  let nodes := List.range labels.size
  let g : Graph := { labels, edges := nodes.flatMap fun i => nodes.map fun j => (i, r, j) }
  if h : Graph.checkLocal K g = true then return some ⟨g, Graph.checkLocal_sound K g h⟩
  return none

/-- One node for each name and its atomic superclasses. Use two universal
witnesses at opposite ends of the inverse pair, so every path of length
two is already covered. Both the graph and the derivation are checked. -/
private def inverseModel (K : KB) (names : Array String) :
    Option (CModel K × ELBuild.B) := Id.run do
  let [(r, s)] := K.rbox.inv | return none
  if r == s || !K.defs.isEmpty || K.rbox.trans.isEmpty then return none
  unless K.gcis.all (fun
      | (.atom _, .atom _) => true
      | (.atom _, .ex t (.atom _)) => t == r || t == s
      | _ => false) do return none
  let atoms := names.extract 2 names.size
  let some b := ELBuild.build K (atoms.toList.map Concept.atom) (atomicOnly := true)
    | return none
  let mut labels : Array (List String) := #[[]]
  for a in atoms do
    let supers := (b.sups.getD (.atom a) []).filterMap fun
      | (.atom x, _) => some x
      | _ => none
    labels := labels.push supers
  let src := labels.size
  let dst := src + 1
  labels := (labels.push atoms.toList).push atoms.toList
  let edges := (List.range labels.size).flatMap fun i => [(src, r, i), (i, r, dst)]
  let g : Graph := { labels, edges }
  if h : Graph.checkLocal K g = true then return some (⟨g, Graph.checkLocal_sound K g h⟩, b)
  return none

/-- Only a check against the original KB supplies a witness. In particular,
the exclusions in the restricted proposal never prove unsatisfiability. -/
private def classificationModel (K : KB) (tr : Bool) : Option (CModel K) := Id.run do
  if EL.applies K then
    let some g := EL.model? K | return none
    if h : Graph.checkLocal K g = true then return some ⟨g, Graph.checkLocal_sound K g h⟩
    return none
  -- The hybrid attempt targets the TBox after any assertion split.
  if K.gcis.any isAssertion then return none
  for (restrict, merge, universal) in
      [(false, false, false), (false, true, false), (false, false, true), (true, false, false)] do
    let some g := (if universal then EL.universalModel? K else EL.hybrid? K restrict merge)
      | continue
    let mode := fun _ : Unit => s!"restricted={restrict}, merge={merge}, universal={universal}"
    if h : Graph.checkLocal K g = true then
      return trace tr (fun _ => s!"hybrid: accepted {g.n} nodes, {mode ()}")
        (some ⟨g, Graph.checkLocal_sound K g h⟩)
    if trace tr (fun _ => s!"hybrid: rejected, {mode ()}: {failedInclusion K g}") restrict then
      return none
  return none

/-- Alternatives of a union at the root of an inclusion. -/
private def unionArms : Concept → List Concept
  | .or a b => unionArms a ++ unionArms b
  | c => [c]

/-- Try opposite choices for disjunctions on the right. A stronger
projection can refute subsumptions only through a model of the original KB. -/
def unionModels (K : KB) (names : Array String) : Array (CModel K) := Id.run do
  if !K.rbox.inv.isEmpty || K.gcis.any isAssertion then return #[]
  let incs := EL.inclusions K
  if !incs.any (fun | (_, .or ..) => true | _ => false) then return #[]
  let rows := incs.map fun (a, b) => (unionArms a, unionArms b)
  if !rows.all (fun (l, r) => l.all EL.isEL && r.all EL.isEL) then return #[]
  let mut models := #[]
  for left in [true, false] do
    let gcis := rows.flatMap fun (l, r) =>
      let d := (if left then r else r.reverse).headD .top
      l.map (·, d)
    -- Retain names that occur only in an unchosen alternative.
    let gcis := gcis ++ names.toList.map fun n => (Concept.atom n, Concept.atom n)
    let some g := EL.hybrid? { K with gcis, defs := [] } false | continue
    if h : Graph.checkLocal K g = true then
      models := models.push (⟨g, Graph.checkLocal_sound K g h⟩ : CModel K)
  return models

/-- `classify`, also returning every checked model behind its answers: each name found
satisfiable and each refuted pair has a witness node in one of them. -/
def classifyCore (K : KB) (names0 : List String) (fuel : Nat := defaultFuel)
    (seed : Array (CModel K) := #[]) (usePre : Bool := false) (valueless : Bool := false) :
    Hier × Array (CModel K) := Id.run do
  let names := (["TOP", "BOTTOM"] ++ names0.filter (fun a => a != "TOP" && a != "BOTTOM")).toArray
  let n := names.size
  let tr := optOn "trace"
  let P := K.prep
  let mut st : Stats := trace tr (fun _ => s!"prepared: {n} names, {K.gcis.length} inclusions, {K.defs.length} definitions") {}
  -- A checked model from EL saturation, possibly on a projection of the TBox.
  let compact := compactModel K names
  let pair := if compact.isSome then none else inverseModel K names
  let elModel := compact.orElse fun _ => (pair.map Prod.fst).orElse fun _ => classificationModel K tr
  st := trace tr (fun _ => s!"EL model: {elModel.isSome}") st
  -- Pre-model reuse (v0.38): a search from the pre-model first, which can only find models
  let pre := if usePre then K.premodel fuel P else none
  st := trace tr (fun _ => s!"pre-model: {pre.isSome}") st
  -- The TBox alone (v0.42): every model of K is one of its TBox, so a test unsatisfiable
  -- without the assertions is unsatisfiable in K (`KB.unsat_of_gcis`). Its models prove nothing in K.
  let KT : KB := { K with gcis := K.tboxPart }
  let PT := if usePre then some KT.prep else none
  let tboxQ := fun (c : Concept) => match PT with
    | some P' => match isSatI KT c fuel (P := P') with
      | .unsat h => some (KVerdict.unsat (KB.unsat_of_gcis K.tboxPart_sub h) : KVerdict K c)
      | _ => none
    | none => none
  -- Try folding repeated subtrees across branches even with inverse roles.
  -- A failed model check or exhausted search falls back to ancestor blocking.
  let foldInv := !usePre && !K.rbox.inv.isEmpty && K.rbox.chains.isEmpty
  let proposal := if foldInv then { P with X := { P.X with foldInv := true } } else P
  -- 0: from scratch, 1: from the pre-model, 2: from the TBox alone
  let satQ := fun (c : Concept) => match tboxQ c with
    | some v => (v, 2)
    | none => match pre.bind (isSatFrom K c fuel P ·) with
      | some v => (v, 1)
      | none =>
        let v := isSatI K c fuel (P := proposal)
        if foldInv && (v matches .unknown _) then (isSatI K c fuel (P := P), 0)
        else (v, 0)
  -- EL certificate (v0.57): an unproved saturation writes the derivation of every EL subsumption it
  -- finds, `ELCert.check` checks it, and the checked facts between names are answers with proofs
  let cert : Option { out : Array (Concept × Concept) // ELCert.Good K out } :=
    -- The checked partitions already separate every distinct pair of atoms.
    if compact.isSome then none else
    match (pair.map Prod.snd).orElse (fun _ => ELBuild.build K (names.toList.map nameConcept)) with
    | some b => match hc : ELCert.check K b.steps with
      | some out => some ⟨out, ELCert.check_sound hc⟩
      | none => none
    | none => none
  let certIdx : Std.HashMap (Concept × Concept) Nat := match cert with
    | some c => c.1.zipIdx.foldl (fun m (f, i) => match f with
        | (.atom _, .atom _) | (.atom _, .bot) | (.atom _, .top) => m.insert f i
        | _ => m) {}
    | none => {}
  let certSub := fun (c d : Concept) => (match cert, certIdx[(c, d)]? with
    | some ⟨out, hg⟩, some i => if hq : out[i]? = some (c, d) then some (PLift.up (hg i _ hq)) else none
    | _, _ => none : Option (PLift (K.Sub c d)))
  st := trace tr (fun _ => s!"certificate: {certIdx.size} facts") st
  let mut unsat := Array.replicate n false
  let mut unk : List String := []
  -- candidate superclasses: none = not yet satisfiable-tested (or unsat / unknown)
  let mut cand : Array CRow := Array.replicate n .untested
  let mut models : Array (CModel K) := seed
  let idx := nameIndex names
  -- EL saturation: for an EL knowledge base its canonical model answers every satisfiability
  -- test and refutes every subsumption that does not hold. Only a candidate: the checker decides.
  if let some m := elModel then if !valueless || m.g.vals.isEmpty then models := models.push m
  if elModel.isNone && seed.isEmpty then
    for m in unionModels K names0.toArray do
      if !valueless || m.g.vals.isEmpty then models := models.push m
  -- 1. satisfiability of every name, collecting checked models
  let mut seen : Std.HashSet String := {}
  let mut anyNode := false
  for m in models do
    anyNode := anyNode || 0 < m.g.n
    for l in m.g.labels do for x in l do seen := seen.insert x
  -- Group tests (v0.48), interleaved with single tests and kept while they are cheaper. A group of
  -- the next untested names is tried after `wait` single tests; it stays if its time per name it
  -- settled is under half the mean time of a single test, then the next group is larger. Otherwise
  -- the groups get smaller and the wait doubles.
  let grouping := groupAll || pre.isSome
  let base := match pre with | some p => p | none => CG.init K P.T .top
  let mut gk := 8
  let mut wait := 2
  let mut backoff := 8
  let mut single := 0
  let mut nSingle := 0
  -- The group size is probed (v0.60): after `period` good groups of one size, four groups of the
  -- neighboring size are tried, and kept only if a covered name costs a fifth less
  let mut accT := 0
  let mut accC := 0
  let mut cnt := 0
  let mut home := 0
  let mut homeCost := 0
  let mut trial := false
  let mut up := false
  let mut period := 8
  for a in [0:n] do
    if a % 64 == 0 then
      st := trace tr (fun _ => s!"p1 {a}/{n}: {st.satTests} tests, {st.satHits} hits, {st.groups} groups, {models.size} models") st
    let c := nameConcept names[a]!
    let known := if names[a]! == "TOP" then anyNode else names[a]! != "BOTTOM" && seen.contains names[a]!
    if known then
      st := { st with satHits := st.satHits + 1 }
      cand := cand.set! a .full
      continue
    -- K ⊨ c ⊑ ⊥ from the certificate: c is unsatisfiable
    if let some _ := certSub c .bot then
      st := { st with cert := st.cert + 1 }
      unsat := unsat.set! a true
      continue
    if grouping && wait == 0 then
      let grp := ((List.range' a (n - a)).filterMap fun b =>
        let x := names[b]!
        if x == "TOP" || x == "BOTTOM" || seen.contains x then none else some x).take gk
      if 2 ≤ grp.length then
        let before := models.size
        let seen0 := seen.size
        let (ms, dt) := timed fun _ => groupModels K proposal base fuel valueless 6 grp models
        models := ms
        st := { st with groups := st.groups + 1 }
        for m in models.extract before models.size do
          anyNode := anyNode || 0 < m.g.n
          for l in m.g.labels do for x in l do seen := seen.insert x
        if dt * 2 < single * (seen.size - seen0) then
          backoff := 8
          if home == 0 then
            gk := min groupSize (2 * gk)
            if gk == groupSize then home := gk
          else
            accT := accT + dt; accC := accC + (seen.size - seen0); cnt := cnt + 1
            if (if trial then 4 else period) ≤ cnt then
              let per := accT * 1000 / max accC 1
              let step := fun (k : Nat) (u : Bool) => if u then min groupSize (4 * k) else max 4 (k / 4)
              if trial then
                if per * 5 < homeCost * 4 then
                  home := gk; homeCost := per; period := 8
                  if step gk up == gk then trial := false
                  else gk := step gk up
                else
                  trial := false; gk := home; up := !up; period := min 256 (2 * period)
              else
                homeCost := per
                if step home up == home then up := !up
                trial := true; gk := step home up
              accT := 0; accC := 0; cnt := 0
        else
          gk := max 2 (gk / 2); wait := backoff; backoff := 2 * backoff
        if seen.contains names[a]! then
          st := { st with satHits := st.satHits + 1 }
          cand := cand.set! a .full
          continue
    if wait > 0 then wait := wait - 1
    st := { st with satTests := st.satTests + 1 }
    let ((v, hit), dt) := timed fun _ => satQ c
    single := (single * min nSingle 15 + dt) / (min nSingle 15 + 1)
    if 1000000 ≤ dt then st := trace tr (fun _ => s!"slow sat test {names[a]!}: {dt / 1000} ms") st
    nSingle := nSingle + 1
    if hit == 1 then st := { st with pre := st.pre + 1 }
    if hit == 2 then st := { st with tbox := st.tbox + 1 }
    match v with
    | .unsat _ => unsat := unsat.set! a true
    | .sat g _ _ =>
      match usable K P valueless g with
      | some m =>
        cand := cand.set! a .full
        models := models.push m
        anyNode := anyNode || 0 < m.g.n
        for l in m.g.labels do for x in l do seen := seen.insert x
      | none => unk := names[a]! :: unk
    | .unknown _ => unk := names[a]! :: unk
  st := trace tr (fun _ => s!"p1 done: {st.satTests} tests, {st.groups} groups, {models.size} models") st
  for m in models do cand := refine names idx m cand
  -- 2. subsumption tests for the remaining candidates
  -- Enhanced traversal (v0.29): rows with few candidates (high in the hierarchy) first, and in a
  -- row the most specific candidates first. Proving a ⊑ b adds b's known superclasses to a's: K ⊨
  -- a ⊑ b and K ⊨ b ⊑ c give K ⊨ a ⊑ c, so they need no test of their own.
  let count : Array Nat := cand.map (·.count n)
  let order := (Array.range n).qsort fun i j =>
    count[i]! < count[j]! || (count[i]! == count[j]! && i < j)
  -- unsatisfiable names have no row: they are below everything (`Hier.has`)
  let mut sup : Array (Std.HashSet Nat) :=
    (Array.range n).map fun i => if unsat[i]! then ∅ else (∅ : Std.HashSet Nat).insert i
  let mut rank := Array.replicate n 0
  for k in [0:n] do rank := rank.set! order[k]! k
  let descending := order.reverse
  let mut row_ := 0
  st := trace tr (fun _ => s!"p2 start: {count.foldl (· + ·) 0} candidates") st
  for a in order do
    if row_ % 128 == 0 then
      st := trace tr (fun _ => s!"p2 {row_}/{n}: {st.subTests} tests, {st.cert} cert, {st.told} told, {models.size} models") st
    row_ := row_ + 1
    if unsat[a]! then continue
    -- the candidates of the row, the most specific first; the row only shrinks while it is processed
    let row := match cand[a]! with
      | .untested => #[]
      | .full => descending
      | .part lst => lst.qsort fun i j => rank[j]! < rank[i]!
    for b in row do
      if a == b || unsat[b]! || sup[a]!.contains b then continue
      match cand[a]! with
      | .untested => continue
      | s =>
        if !s.mem b then continue
        let c := nameConcept names[a]!
        let d := nameConcept names[b]!
        if let some _ := certSub c d then
          st := { st with cert := st.cert + 1 }
          let above := sup[b]!
          sup := sup.modify a fun row => above.fold (·.insert ·) row
          continue
        if (told? K c d).isSome then
          st := { st with told := st.told + 1 }
          let above := sup[b]!
          sup := sup.modify a fun row => above.fold (·.insert ·) row
          continue
        -- Limit speculative merges. Large graphs and nominal interactions are
        -- better left to search.
        if K.defs.length + K.gcis.length ≤ 64 then
          let merged := do
            let l ← models.find? (fun m => m.g.holds K.rbox c 0)
            let r ← models.find? (fun m => !m.g.holds K.rbox d 0)
            mergeWitness l r c d
          if let some m := merged then
            st := { st with merged := st.merged + 1 }
            models := models.push m
            cand := refine names idx m cand
            continue
        st := { st with subTests := st.subTests + 1 }
        let ((v, hit), dt) := timed fun _ => satQ (c ⊓ ∼d)
        if 1000000 ≤ dt then st := trace tr (fun _ => s!"slow sub test {names[a]!} {names[b]!}: {dt / 1000} ms") st
        if hit == 1 then st := { st with pre := st.pre + 1 }
        if hit == 2 then st := { st with tbox := st.tbox + 1 }
        let v : KSubVerdict K c d := match v with
          | .unsat h => .yes ((KB.sub_iff K c d).2 h)
          | .sat g root h => .no g root fun hs => (KB.sub_iff K c d).1 hs h
          | .unknown why => .unknown why
        match v with
        | .yes _ =>
          let above := sup[b]!
          sup := sup.modify a fun row => above.fold (·.insert ·) row
        | .no g _ _ =>
          match usable K P valueless g with
          | some m =>
            models := models.push m
            cand := refine names idx m cand
          | none => unk := s!"{names[a]!} ⊑ {names[b]!}" :: unk
        | .unknown _ => unk := s!"{names[a]!} ⊑ {names[b]!}" :: unk
  st := trace tr (fun _ => s!"end: {st.subTests} subsumption tests") { st with models := models.size, unknown := unk.length }
  return ({ names, sup, unsat, unk := unk.reverse, stats := st }, models)

/-- Classification with the ABox set aside (v0.28), as HermiT and Pellet do. When the TBox and the
definitions mention no nominal and no data range, the subsumptions between names of a consistent
knowledge base do not depend on its assertions {a} ⊑ C (`KB.not_sub_of_split`, proved with the
disjoint union of two models). One consistency check of K, then the names are classified against
the TBox alone: its proofs hold in K (`KB.sub_of_gcis`), its counter-models refute in K, and its
satisfiable names are satisfiable in K (`KB.sat_of_split`). -/
def classify (K : KB) (names0 : List String) (fuel : Nat := defaultFuel) : Hier := Id.run do
  -- Data ranges in the TBox and a large ABox: with a model of K from the abstraction, the names are
  -- classified against the TBox with models without data values (v0.59). Kept only if complete
  if !K.splitOKB && K.splitDataB then
    let tr := optOn "trace"
    if let some w := Abstract.checked? K fuel tr then
      let KT : KB := { K with gcis := trace tr (fun _ => "abstraction: accepted, data split") K.tboxPart }
      -- Only valueless seeds can be used with this split.
      let seed : Array (CModel KT) := if !w.seed.vals.isEmpty then #[] else match CModel.of? KT w.seed with
        | some m => #[m]
        | none => #[]
      let h := (classifyCore KT names0 fuel (seed := seed) (valueless := true)).1
      if h.unk.isEmpty then return { h with stats := { h.stats with satTests := h.stats.satTests + 1 } }
  -- Many nominals in the TBox: search from a pre-model first (v0.38)
  let usePre := 16 ≤ (K.nomsWith .top).length && !K.splitOKB
  if K.gcis.all (!isAssertion ·) || !K.splitOKB then return (classifyCore K names0 fuel (usePre := usePre)).1
  -- Consistency from the checked EL model, with its nominals (v0.58): a model of K is a witness
  let tr := optOn "trace"
  if let some g := EL.model? K then
    if 0 < trace tr (fun _ => s!"consistency: EL model built, {g.n} nodes") g.n && Graph.checkLocal K g then
      let h := (classifyCore { K with gcis := K.tboxPart } names0 fuel).1
      return { h with stats := { h.stats with satTests := h.stats.satTests + 1 } }
  -- A large ABox: a model unfolded from one individual per type (Dali/Abstract.lean). Only a
  -- candidate; the checker decides
  if let some w := Abstract.checked? K fuel tr then
    -- The small model is one of the TBox too (checked again): a seed for the satisfiability phase
    let KT : KB := { K with gcis := trace tr (fun _ => "abstraction: accepted") K.tboxPart }
    let seed : Array (CModel KT) := match CModel.of? KT w.seed with
      | some m => #[m]
      | none => #[]
    let h := (classifyCore KT names0 fuel (seed := seed)).1
    return { h with stats := { h.stats with satTests := h.stats.satTests + 1 } }
  match isSatI (trace tr (fun _ => "consistency: tableau next") K) .top fuel with
  | .unsat _ =>
    let names := (["TOP", "BOTTOM"] ++ names0.filter (fun a => a != "TOP" && a != "BOTTOM")).toArray
    let n := names.size
    return { names, sup := Array.replicate n ∅,
             unsat := Array.replicate n true, unk := [], stats := { satTests := 1 } }
  | .unknown _ => return (classifyCore K names0 fuel).1
  | .sat .. =>
    let h := (classifyCore { K with gcis := K.tboxPart } names0 fuel).1
    return { h with stats := { h.stats with satTests := h.stats.satTests + 1 } }

namespace Hier

def idx (h : Hier) (a : String) : Option Nat := h.names.idxOf? a

/-- Whether names[i] ⊑ names[j] was proved -/
def has (h : Hier) (i j : Nat) : Bool := h.unsat[i]! || h.sup[i]!.contains j

/-- The superclasses of names[i], ascending -/
def supers (h : Hier) (i : Nat) : List Nat :=
  if h.unsat[i]! then List.range h.names.size
  else (h.sup[i]!.toArray.qsort (· < ·)).toList

/-- Names equivalent to names[i] (including itself); unsatisfiable names are equivalent to BOTTOM -/
def eqv (h : Hier) (i : Nat) : List Nat := (h.supers i).filter fun j => h.has j i

/-- Direct superclasses of names[i], as the union of their equivalence classes -/
def parents (h : Hier) (i : Nat) : List Nat :=
  let strict := (h.supers i).filter fun j => !h.has j i
  strict.filter fun j => !strict.any fun k => h.has k j && !h.has j k

def children (h : Hier) (i : Nat) : List Nat :=
  let n := h.names.size
  let strict := (List.range n).filter fun j => h.has j i && !h.has i j
  strict.filter fun j => !strict.any fun k => h.has j k && !h.has k j

end Hier

end Dali
