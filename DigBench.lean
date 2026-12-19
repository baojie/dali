import Dali.DIG
import Dali.SHI
open Dali

def readInput (f : String) : IO String := do
  let b ← IO.FS.readBinFile f
  return (String.fromUTF8? b).getD (String.ofList (b.toList.map fun u => Char.ofNat u.toNat))

def main (args : List String) : IO UInt32 := do
  match args with
  | [kb, asks, index] =>
    let t ← IO.monoMsNow
    match DIG.read (← readInput kb) (← readInput asks) with
    | .error why => IO.println s!"unsupported\t{why}"; return 0
    | .ok d =>
      let (ts, qs) := DIG.print d
      match DIG.read ts qs with
      | .error e => throw (IO.userError s!"round-trip parse failed: {e}")
      | .ok d' => if !DIG.same d d' then throw (IO.userError "DIG round-trip changed KB or queries")
      if index == "list" then
        for q in d.queries do IO.println s!"{q.id}\t{q.expected}"
        return 0
      let some q := d.queries.find? (·.id == index) | throw (IO.userError "missing query id")
      let (answer, cert) := if q.sub then
          match isSubI d.kb q.left q.right with
          | .yes _ => ("true", "proof") | .no .. => ("false", "model") | .unknown _ => ("unknown", "none")
        else match isSatI d.kb q.left with
          | .sat .. => ("true", "model") | .unsat _ => ("false", "proof") | .unknown _ => ("unknown", "none")
      IO.println s!"{q.id}\t{q.expected}\t{answer}\t{(← IO.monoMsNow) - t}\t{cert}"
      return 0
  | _ => IO.eprintln "usage: dalidig KB.xmlf QUERIES.xmlf QUERY_ID|list"; return 1
