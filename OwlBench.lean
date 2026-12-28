import Dali.Entail
import Dali.Define
import Dali.Classify
import Lean.Data.Json
import Std.Data.HashMap

/-! The untrusted front end passes two arrays of normalized axioms as JSON.
The executable never sees the expected answer. -/
open Lean Dali Dali.Entail

private def value (j : Json) : Except String Value := do
  match (← j.getArr?).toList with
  | [.str "num", n, d] => return .num (mkRat (← n.getInt?) (← d.getNat?))
  | [.str "disc", .str s, k] => return .disc s (← k.getInt?)
  | [.str "text", .str s, .str l] => return .text s l
  | [.str "time", n, d, .null] => return .time (mkRat (← n.getInt?) (← d.getNat?)) .none
  | [.str "time", n, d, z] => return .time (mkRat (← n.getInt?) (← d.getNat?)) (.offset (← z.getInt?))
  | _ => throw "invalid value"

private def range (l : List Json) : Except String DAtom := do
  match l with
  | [.str "any"] => return .any
  | [.str "num"] => return .num
  | [.str "dec"] => return .dec
  | [.str "int"] => return .int
  | [.str "text"] => return .text
  | [.str "plain"] => return .plain
  | [.str "time"] => return .time
  | [.str "zoned"] => return .zoned
  | [.str "tle", b, n, d] => return .tle (← b.getBool?) (mkRat (← n.getInt?) (← d.getNat?))
  | [.str "tge", b, n, d] => return .tge (← b.getBool?) (mkRat (← n.getInt?) (← d.getNat?))
  | [.str "sort", .str s] => return .sort s
  | [.str "dle", .str s, k] => return .dle s (← k.getInt?)
  | [.str "dge", .str s, k] => return .dge s (← k.getInt?)
  | [.str "le", b, n, d] => return .le (← b.getBool?) (mkRat (← n.getInt?) (← d.getNat?))
  | [.str "ge", b, n, d] => return .ge (← b.getBool?) (mkRat (← n.getInt?) (← d.getNat?))
  | [.str "value", v] => return .value (← value v)
  | [.str "pat", l, .str r] => match Re.parse r with
    | some _ => return .pat (← l.getBool?) r
    | none => throw s!"invalid pattern {r}"
  | _ => throw "invalid data range"

private partial def concept (j : Json) : Except String Concept := do
  match (← j.getArr?).toList with
  | [.str "top"] => return .top
  | [.str "bot"] => return .bot
  | [.str "atom", .str n] => return .atom n
  | [.str "nom", .str n] => return .nom n
  | [.str "self", .str r] => return .self r
  | .str "data" :: rest => return .data (← range rest)
  | [.str "neg", c] => return .neg (← concept c)
  | [.str "and", c, d] => return .and (← concept c) (← concept d)
  | [.str "or", c, d] => return .or (← concept c) (← concept d)
  | [.str "ex", .str r, c] => return .ex r (← concept c)
  | [.str "all", .str r, c] => return .all r (← concept c)
  | [.str "min", n, .str r] => return .atLeast (← n.getNat?) r .top
  | [.str "max", n, .str r] => return .atMost (← n.getNat?) r .top
  | [.str "min", n, .str r, c] => return .atLeast (← n.getNat?) r (← concept c)
  | [.str "max", n, .str r, c] => return .atMost (← n.getNat?) r (← concept c)
  | _ => throw "invalid concept"

private def roles (j : Json) : Except String (List Role) := do
  (← j.getArr?).toList.mapM (·.getStr?)

private def premises (j : Json) : Except String KB := do
  let mut k : KB := {}
  for ax in ← j.getArr? do
    let b := k.rbox
    match (← ax.getArr?).toList with
    | [.str "sub", c, d] => k := { k with gcis := (← concept c, ← concept d) :: k.gcis }
    | [.str "incl", .str r, .str s] => k := { k with rbox := { b with incl := (r,s) :: b.incl } }
    | [.str "inv", .str r, .str s] => k := { k with rbox := { b with inv := (r,s) :: b.inv } }
    | [.str "trans", .str r] => k := { k with rbox := { b with trans := r :: b.trans } }
    | [.str "chain", rs, .str t] =>
      k := { k with rbox := { b with chains := (← roles rs, t) :: b.chains } }
    | [.str "disj", .str r, .str s] => k := { k with rbox := { b with disj := (r,s) :: b.disj } }
    | _ => throw "invalid premise"
  return k

/-! Short names as shared objects. The reader builds a fresh `String` for every occurrence of a name,
and class IRIs are long and often of the same length, so most name comparisons of the checker and of
classification (`List.elem`, `Concept` equality, the node tables) end in a byte comparison. Here every
distinct name becomes a short name `n0`, `n1`, … and every occurrence of it is the same object, so equal
names are equal by pointer and different ones differ in a few bytes. The original names come back
when the answer is printed. This renames the vocabulary of the problem one to one. -/
private structure Names where
  short : Std.HashMap String String := {}
  orig : Array String := #[]

private abbrev Intern := StateM Names

private def sh (s : String) : Intern String := do
  let st ← get
  match st.short[s]? with
  | some t => return t
  | none =>
    let t := "n" ++ toString st.orig.size
    set { short := st.short.insert s t, orig := st.orig.push s : Names }
    return t

private def internC : Concept → Intern Concept
  | .atom a => return .atom (← sh a)
  | .nom a => return .nom (← sh a)
  | .self r => return .self (← sh r)
  | .neg c => return .neg (← internC c)
  | .and c d => return .and (← internC c) (← internC d)
  | .or c d => return .or (← internC c) (← internC d)
  | .ex r c => return .ex (← sh r) (← internC c)
  | .all r c => return .all (← sh r) (← internC c)
  | .atLeast n r c => return .atLeast n (← sh r) (← internC c)
  | .atMost n r c => return .atMost n (← sh r) (← internC c)
  | c => return c

private def internKB (k : KB) : Intern KB := do
  let pair := fun (p : String × String) => return (← sh p.1, ← sh p.2)
  let b := k.rbox
  return { defs := ← k.defs.mapM fun (a, c) => return (← sh a, ← internC c)
           gcis := ← k.gcis.mapM fun (c, d) => return (← internC c, ← internC d)
           rbox := { incl := ← b.incl.mapM pair, trans := ← b.trans.mapM sh, inv := ← b.inv.mapM pair,
                     chains := ← b.chains.mapM fun (rs, t) => return (← rs.mapM sh, ← sh t),
                     disj := ← b.disj.mapM pair } }

private def goals (j : Json) : Except String (List Entail.Goal) := do
  let mut gs := []
  for ax in ← j.getArr? do
    match (← ax.getArr?).toList with
    | [.str "sub", c, d] => gs := Entail.Goal.sub (← concept c) (← concept d) :: gs
    | [.str "incl", .str r, .str s] => gs := Entail.Goal.incl r s :: gs
    | [.str "inv", .str r, .str s] =>
      gs := Entail.Goal.reverse r s :: Entail.Goal.reverse s r :: gs
    | [.str "trans", .str r] => gs := Entail.Goal.trans r :: gs
    | [.str "chain", rs, .str t] => gs := Entail.Goal.chain (← roles rs) t :: gs
    | [.str "disj", .str r, .str s] => gs := Entail.Goal.disj r s :: gs
    | _ => throw "invalid goal"
  return gs.reverse

-- Generating n witnesses also generates n(n-1)/2 inequalities. Either polarity
-- can occur after negation, so budget both upper and lower bounds before search.
private def withinBudget : Concept → Bool
  | .atLeast n _ c | .atMost n _ c => n ≤ 255 && withinBudget c
  | .and c d | .or c d => withinBudget c && withinBudget d
  | .neg c | .ex _ c | .all _ c => withinBudget c
  | _ => true

/-- Classification of the named classes (v0.28): each line is proved by `isSubI`/`isSatI` inside
`classify`, which keeps only verdicts with proofs or checked models. -/
private def classifyNames (k : KB) (names : List String) (orig : Array String) : String := Id.run do
  let k := k.define
  let k := Dali.trace (optOn "trace") (fun _ => s!"define: {k.defs.length} definitions, {k.gcis.length} inclusions") k
  let h := classify k names
  let st := h.stats
  let h := dbgTrace s!"stats: {st.satTests} sat tests, {st.satHits} cache hits, {st.subTests} subsumption tests, {st.told} told, {st.merged} merges, {st.models} models, {st.unknown} unknown, {st.pre} from the pre-model, {st.tbox} from the TBox, {st.groups} groups, {st.cert} from the EL certificate" fun _ => h
  if h.unsat[0]! then return "inconsistent\n"
  let special := fun (a : String) => a == "TOP" || a == "BOTTOM"
  -- `n` + index is a short name; the print names are the originals
  let name := fun (a : String) => if special a then a else orig[(a.drop 1).toNat!]!
  let mut out := ""
  for i in [0:h.names.size] do
    if special h.names[i]! then continue
    if h.unsat[i]! then out := out ++ "unsat\t" ++ name h.names[i]! ++ "\n"; continue
    for j in h.supers i do
      if i != j && !special h.names[j]! then
        out := out ++ "sub\t" ++ name h.names[i]! ++ "\t" ++ name h.names[j]! ++ "\n"
  for u in h.unk do out := out ++ "unknown\t" ++ name u ++ "\n"
  return out

/-- The model behind a "satisfiable" or "not entailed" answer, printed on a second line when the
input has `"show": true`. It has already passed `Graph.check`; this is display only. -/
private def modelJson (g : Graph) (root : Nat) : String :=
  let nodes := (List.range g.n).map fun i => Json.mkObj [
    ("names", toJson ((g.noms.filter (·.2 == i)).map (·.1))),
    ("labels", toJson (g.lab i)),
    ("value", match g.valOf i with | some v => toJson (DAtom.value v).toStr | none => .null)]
  let edges := g.edges.reverse.map fun (i, r, j) => Json.arr #[toJson i, toJson r, toJson j]
  (Json.mkObj [("root", toJson root), ("nodes", toJson nodes), ("edges", toJson edges)]).compress

private def solve (src : String) : Except String String := do
  let j ← Json.parse (Dali.trace (optOn "trace") (fun _ => s!"input {src.length} bytes") src)
  let tr := optOn "trace"
  let j := Dali.trace tr (fun _ => "read: JSON parsed") j
  let k ← premises (← j.getObjVal? "premises")
  let k := Dali.trace tr (fun _ => s!"read: {k.gcis.length} inclusions") k
  if optOn "profile-only" then return k.profile.line
  let k := if optOn "profile" then dbgTrace k.profile.line fun _ => k else k
  if let .ok (.arr ns) := j.getObjVal? "classify" then
    let names ← ns.toList.mapM fun n => n.getStr?
    let ((k, names), st) := (do return (← internKB k, ← names.mapM sh) : Intern _).run {}
    let k := Dali.trace tr (fun _ => s!"read: {st.orig.size} names interned") k
    return classifyNames k names st.orig
  let q ← j.getObjVal? "conclusions"
  let gs ← if q == .null then pure [] else goals q
  let shown := (j.getObjValAs? Bool "show").toOption == some true
  let withModel := fun (g : Graph) (root : Nat) => if shown then "\n" ++ modelJson g root else ""
  let boundedGoals := gs.all fun
    | .sub c d => withinBudget c && withinBudget d
    | _ => true
  if !boundedGoals || !k.gcis.all (fun (c, d) => withinBudget c && withinBudget d) then
    -- Counting can still refute it (v0.26): search once without expanding large numbers
    if q == .null then
      -- A model is checked like any other; numbers above 16 were not expanded, not assumed
      match isSatI k .top (geMax := 16) with
      | .unsat _ => return "false\tproof"
      | .sat g root _ => return "true\tmodel" ++ withModel g root
      | .unknown _ => pure ()
    return "unknown\tnone\tcardinality exceeds expansion budget (255)"
  let run := fun (k : KB) =>
    if q == .null then
      match isSatI k .top with
      | .sat g root _ => "true\tmodel" ++ withModel g root
      | .unsat .. => "false\tproof"
      | .unknown why => "unknown\tnone\t" ++ why
    else
      match Entail.check k defaultFuel gs with
      | .yes .. => "true\tproof"
      | .no m => "false\tcountermodel" ++ withModel m.graph m.root
      | .unknown why => "unknown\tnone\t" ++ why
  -- `k.define` has the same models (`KB.define_models`), but its search can end in another graph
  let first := run k.define
  return if first.startsWith "unknown" && !k.define.defs.isEmpty then run k else first

def main : IO Unit := do
  match solve (← (← IO.getStdin).getLine) with
  | .ok result => IO.println result
  | .error err => throw (IO.userError err)
