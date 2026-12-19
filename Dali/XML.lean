import Lean

/-! A deliberately small XML fragment reader. DTDs, namespaces and processing instructions
other than the XML declaration are rejected. Errors never yield a partial document. -/
namespace Dali.XML
inductive Node where
  | elem (name : String) (attrs : List (String × String)) (children : List Node)
  | text (value : String)
  deriving BEq, Repr, Inhabited

def escape (s : String) : String :=
  s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;" |>.replace "\"" "&quot;" |>.replace "'" "&apos;"

partial def print : Node → String
  | .text s => escape s
  | .elem n as cs =>
    let a := String.join (as.map fun (k,v) => s!" {k}=\"{escape v}\"")
    if cs.isEmpty then s!"<{n}{a}/>" else s!"<{n}{a}>{String.join (cs.map print)}</{n}>"

partial def decode : List Char → Except String String
  | [] => pure ""
  | '&' :: cs => do
    let es := cs.takeWhile (· != ';')
    let rest := cs.dropWhile (· != ';')
    if rest.isEmpty then throw "malformed XML entity"
    let v ← match String.ofList es with
      | "amp" => pure "&" | "lt" => pure "<" | "gt" => pure ">"
      | "quot" => pure "\"" | "apos" => pure "'"
      | s => throw s!"unsupported XML entity: {s}"
    return v ++ (← decode (rest.drop 1))
  | c :: cs => return String.singleton c ++ (← decode cs)

def ws (cs : List Char) := cs.dropWhile Char.isWhitespace

def name (cs : List Char) : Except String (String × List Char) := do
  let ns := cs.takeWhile fun c => c.isAlphanum || c == '_' || c == '-' || c == '.' || c == ':'
  if ns.isEmpty then throw "malformed XML name"
  let s := String.ofList ns
  if s.contains ':' || s == "xmlns" then throw s!"unsupported XML namespace: {s}"
  return (s, cs.drop ns.length)

partial def attrs (cs : List Char) (acc : List (String × String)) :
    Except String (List (String × String) × Bool × List Char) := do
  match ws cs with
  | '/' :: '>' :: rest => return (acc.reverse, true, rest)
  | '>' :: rest => return (acc.reverse, false, rest)
  | cs =>
    let (k, rest) ← name cs
    if acc.any (·.1 == k) then throw s!"duplicate XML attribute: {k}"
    let rest ← match ws rest with
      | '=' :: rest => pure (ws rest)
      | _ => throw "expected XML attribute '='"
    match rest with
    | q :: rest =>
      if q != '\'' && q != '"' then throw "expected quoted XML attribute"
      let value := rest.takeWhile (· != q)
      if value.contains '<' then throw "unescaped '<' in XML attribute"
      let tail := rest.dropWhile (· != q)
      if tail.isEmpty then throw "unterminated XML attribute"
      attrs (tail.drop 1) ((k, ← decode value) :: acc)
    | [] => throw "unterminated XML tag"

partial def through (endMark : List Char) (cs : List Char) : Except String (List Char) :=
  if endMark.isPrefixOf cs then pure (cs.drop endMark.length) else
  match cs with
  | [] => throw "unterminated XML comment or declaration"
  | _ :: rest => through endMark rest

partial def nodes (cs : List Char) (closing : Option String) (acc : List Node) :
    Except String (List Node × List Char) := do
  match cs with
  | [] => if closing.isSome then throw "unclosed XML element" else return (acc.reverse, [])
  | '<' :: '/' :: rest =>
    let (n, rest) ← name rest
    if closing != some n then throw s!"mismatched XML end tag: {n}"
    match ws rest with
    | '>' :: rest => return (acc.reverse, rest)
    | _ => throw "malformed XML end tag"
  | '<' :: '!' :: '-' :: '-' :: rest => nodes (← through "-->".toList rest) closing acc
  | '<' :: '!' :: _ => throw "unsupported XML DTD or declaration"
  | '<' :: '?' :: rest =>
    if !("xml ".toList.isPrefixOf rest) then throw "unsupported XML processing instruction"
    nodes (← through "?>".toList rest) closing acc
  | '<' :: rest =>
    let (n, rest) ← name rest
    let (as, empty, rest) ← attrs rest []
    let (children, rest) ← if empty then pure ([], rest) else nodes rest (some n) []
    nodes rest closing (.elem n as children :: acc)
  | cs =>
    let txt := cs.takeWhile (· != '<')
    nodes (cs.drop txt.length) closing (.text (← decode txt) :: acc)

def read (s : String) : Except String (List Node) := return (← nodes s.toList none []).1
end Dali.XML
