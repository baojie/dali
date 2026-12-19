import Dali.DIG
import Dali.SHI
open Dali

def Except.isError : Except ε α → Bool
  | .error _ => true | .ok _ => false

deriving instance Inhabited for DIG.Query

def check (b : Bool) (why : String) : IO Unit :=
  unless b do throw (IO.userError why)

def get (e : Except String α) : IO α := match e with
  | .ok v => pure v | .error s => throw (IO.userError s)

def main : IO Unit := do
  let x := XML.Node.elem "a" [("value", "<&\"'>")] [.text "a & b", .elem "b" [] []]
  check ((← get (XML.read (XML.print x))) == [x]) "XML text/attribute entity round-trip"
  for s in ["<a>", "<a></b>", "<a x='1' x='2'/>", "<!DOCTYPE a><a/>",
      "<x:a/>", "<a xmlns='urn:test'/>", "<a x='&bad;'/>", "<a x='<'/>"] do
    check (XML.read s |>.isError) s!"accepted malformed or unsupported XML: {s}"
  let tells := "<defconcept name='A'/><defrole name='r'/><impliesc><catom name='A'/><catom name='B'/></impliesc><equalc><catom name='C'/><not><catom name='D'/></not></equalc><disjoint><catom name='D'/><catom name='E'/></disjoint><functional><inverse><ratom name='r'/></inverse></functional><transitive><ratom name='s'/></transitive><parent><ratom name='r'/><ratom name='s'/></parent>"
  let asks := "<subsumes id='true1'><catom name='B'/><catom name='A'/></subsumes><satisfiable id='true2'><and><some><inverse><ratom name='r'/></inverse><top/></some><all><ratom name='s'/><or><bottom/><catom name='A'/></or></all><atleast num='0'><ratom name='r'/><top/></atleast><atmost num='2'><inverse><inverse><ratom name='r'/></inverse></inverse><top/></atmost></and></satisfiable>"
  let d ← get (DIG.read tells asks)
  let (ts,qs) := DIG.print d
  check (DIG.same d (← get (DIG.read ts qs))) "DIG KB/query round-trip"
  let unused ← get (DIG.read "<defrole name='unused'/><disjoint><some><ratom name='r'/><top/></some></disjoint>" "")
  let (ut,uq) := DIG.print unused
  check (DIG.same unused (← get (DIG.read ut uq))) "round-trip role inventory after normalization"
  let q := d.queries.head!
  check (q.left == .atom "A" && q.right == .atom "B") "DIG subsumes argument direction"
  match isSubI d.kb q.left q.right with
  | .yes _ => pure () | _ => throw (IO.userError "subsumption proof missing")
  let rs ← get (XML.read "<ratom name='-r'/><inverse><ratom name='r'/></inverse>")
  let r ← get (DIG.role rs[0]!)
  let s ← get (DIG.role rs[1]!)
  check (r != s) "inverse role name collision"
  for bad in ["<atleast num='bad'><ratom name='r'/><top/></atleast>",
      "<unknown/>", "<top name='ignored'/>", "<some><ratom name='r'/></some>"] do
    check ((DIG.read "" s!"<satisfiable id='true1'>{bad}</satisfiable>").isError) "unsupported concept accepted"
  for bad in ["<defconcept name='A' ignored='yes'/>", "<unknown/>", "<defrole/>"] do
    check ((DIG.read bad "").isError) "unsupported tell accepted"
  check ((DIG.read "" "<satisfiable id='maybe'><top/></satisfiable>").isError) "unknown expectation accepted"
  IO.println "Reader tests passed: XML errors/entities, DIG round-trip, direction, roles, unsupported input."
