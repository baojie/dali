import Dali.XML
import Dali.KRSS

/-! DIG fragments are untrusted input. Unsupported syntax fails explicitly. Role names use
separate forward/inverse encodings, so generated inverse names cannot collide with input names. -/
namespace Dali.DIG
open XML
structure Query where
  id : String
  sub : Bool
  left : Concept
  right : Concept := .top
  expected : Bool
  deriving BEq, Repr
structure Document where
  kb : KB := {}
  queries : List Query := []

def elements (ns : List Node) : Except String (List Node) := do
  ns.filterM fun n => match n with
    | .text s => if s.toList.all Char.isWhitespace then pure false else throw "unsupported DIG text"
    | _ => pure true

def shape (n : Node) (allowed : List String := []) : Except String (String × List (String × String) × List Node) := do
  match n with
  | .text _ => throw "expected DIG element"
  | .elem tag as cs =>
    for (k, _) in as do
      if !allowed.contains k then throw s!"unsupported DIG attribute: {tag}/@{k}"
    return (tag, as, ← elements cs)

def required (as : List (String × String)) (key : String) : Except String String :=
  match as.lookup key with
  | some v => if v.isEmpty then .error s!"empty DIG {key}" else .ok v
  | none => .error s!"missing DIG {key}"

partial def role (n : Node) (back : Bool := false) : Except String Role := do
  let (tag, as, cs) ← shape n ["name"]
  match tag, cs with
  | "ratom", [] => return (if back then "-" else "+") ++ (← required as "name")
  | "inverse", [r] =>
    if !as.isEmpty then throw "unexpected inverse attributes"
    role r (!back)
  | _, _ => throw s!"unsupported DIG role: {tag}"

partial def concept (n : Node) : Except String Concept := do
  let (tag, as, cs) ← shape n ["name", "num"]
  let keys := as.map Prod.fst
  if keys.any (fun k => if tag == "catom" then k != "name" else if tag == "atleast" || tag == "atmost" then k != "num" else true) then
    throw s!"unexpected DIG attributes: {tag}"
  match tag, cs with
  | "top", [] => return .top
  | "bottom", [] => return .bot
  | "catom", [] => return .atom (← required as "name")
  | "not", [c] => return .neg (← concept c)
  | "and", cs => return KRSS.conjL (← cs.mapM concept)
  | "or", cs => return KRSS.disjL (← cs.mapM concept)
  | "some", [r,c] => return .ex (← role r) (← concept c)
  | "all", [r,c] => return .all (← role r) (← concept c)
  | "atleast", [r,c] | "atmost", [r,c] =>
    let value ← required as "num"
    let some num := value.toNat? | throw s!"invalid DIG cardinality: {value}"
    return (if tag == "atleast" then Concept.atLeast else Concept.atMost) num (← role r) (← concept c)
  | _, _ => throw s!"unsupported DIG concept: {tag}"

partial def roles : Node → List String
  | .text _ => []
  | .elem tag as cs => (if tag == "ratom" || tag == "defrole" then (as.lookup "name").toList else []) ++ cs.flatMap roles

def tell (K : KB) (n : Node) : Except String KB := do
  let (tag, as, cs) ← shape n ["name"]
  if tag != "defconcept" && tag != "defrole" && !as.isEmpty then throw s!"unexpected DIG attributes: {tag}"
  match tag, cs with
  | "defconcept", [] | "defrole", [] =>
    let _ ← required as "name"
    return K
  | "impliesc", [c,d] => return { K with gcis := K.gcis ++ [(← concept c, ← concept d)] }
  | "equalc", [c,d] =>
    let c ← concept c
    let d ← concept d
    return { K with gcis := K.gcis ++ [(c,d),(d,c)] }
  | "disjoint", cs =>
    let cs ← cs.mapM concept
    let pairs := cs.zipIdx.flatMap fun (c,i) => (cs.drop (i+1)).map fun d => (c, Concept.neg d)
    return { K with gcis := K.gcis ++ pairs }
  | "impliesr", [r,s] | "parent", [r,s] =>
    return { K with rbox.incl := K.rbox.incl ++ [(← role r, ← role s)] }
  | "transitive", [r] => return { K with rbox.trans := K.rbox.trans ++ [← role r] }
  | "functional", [r] => return { K with gcis := K.gcis ++ [(.top, .atMost 1 (← role r) .top)] }
  | _, _ => throw s!"unsupported DIG tell: {tag}"

def ask (n : Node) : Except String Query := do
  let (tag, as, cs) ← shape n ["id"]
  let id ← required as "id"
  let expected ← if id.startsWith "true" then pure true else if id.startsWith "false" then pure false else throw s!"unsupported expected-answer id: {id}"
  match tag, cs with
  | "satisfiable", [c] => return { id, expected, sub := false, left := ← concept c }
  -- DIG asks whether the first concept subsumes the second.
  | "subsumes", [super, sub] => return { id, expected, sub := true, left := ← concept sub, right := ← concept super }
  | _, _ => throw s!"unsupported DIG ask: {tag}"

def read (tells asks : String) : Except String Document := do
  let ts ← elements (← XML.read tells)
  let qs ← elements (← XML.read asks)
  let names := ((ts ++ qs).flatMap roles).eraseDups.mergeSort (· ≤ ·)
  let kb ← ts.foldlM tell { rbox.inv := names.map fun r => ("+" ++ r, "-" ++ r) }
  let queries ← qs.mapM ask
  if (queries.map (·.id)).eraseDups.length != queries.length then throw "duplicate DIG query id"
  return { kb, queries }

def el (tag : String) (cs : List Node := []) (as : List (String × String) := []) : Node := .elem tag as cs

def printRole (r : Role) : Node :=
  let a := el "ratom" [] [("name", (r.drop 1).toString)]
  if r.startsWith "-" then el "inverse" [a] else a

partial def printConcept : Concept → Node
  | .top => el "top" | .bot => el "bottom"
  | .atom a => el "catom" [] [("name",a)]
  | .neg c => el "not" [printConcept c]
  | .and c d => el "and" [printConcept c, printConcept d]
  | .or c d => el "or" [printConcept c, printConcept d]
  | .ex r c => el "some" [printRole r, printConcept c]
  | .all r c => el "all" [printRole r, printConcept c]
  | .atLeast n r c => el "atleast" [printRole r, printConcept c] [("num",toString n)]
  | .atMost n r c => el "atmost" [printRole r, printConcept c] [("num",toString n)]
  | .nom a => el "unsupported-nominal" [] [("name",a)]
  | .self r => el "unsupported-self" [printRole r]
  | .data a => el "unsupported-data" [] [("range",a.toStr)]

/-- Printer for documents produced by `read` (which have no definitions or nominals). -/
def print (d : Document) : String × String :=
  let ts := d.kb.gcis.map (fun (c,e) => el "impliesc" [printConcept c, printConcept e]) ++
    d.kb.rbox.incl.map (fun (r,s) => el "impliesr" [printRole r, printRole s]) ++
    d.kb.rbox.trans.map (fun r => el "transitive" [printRole r]) ++
    d.kb.rbox.inv.map (fun (r,_) => el "defrole" [] [("name", (r.drop 1).toString)])
  -- Inverse declarations are generated from mentioned roles, including query-only roles.
  let qs := d.queries.map fun q => el (if q.sub then "subsumes" else "satisfiable")
    (if q.sub then [printConcept q.right, printConcept q.left] else [printConcept q.left]) [("id",q.id)]
  (String.join (ts.map XML.print), String.join (qs.map XML.print))

def same (a b : Document) : Bool :=
  a.kb.defs == b.kb.defs && a.kb.gcis == b.kb.gcis &&
  a.kb.rbox.incl == b.kb.rbox.incl && a.kb.rbox.trans == b.kb.rbox.trans &&
  a.kb.rbox.inv == b.kb.rbox.inv && a.queries == b.queries
end Dali.DIG
