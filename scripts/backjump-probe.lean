import Dali
open Dali

def main (args : List String) : IO Unit := do
  unless args.length == 3 && ["old", "jump", "semantic", "cache"].contains args[0]! do
    throw (IO.userError "usage: lake env lean --run scripts/backjump-probe.lean {old|jump|semantic|cache} FILE.tkb CONCEPT")
  let mode := args[0]!
  let src ← IO.FS.readFile args[1]!
  let (K, _, _) := KRSS.readTBox src
  let c := Concept.atom args[2]!
  let T := K.absorb
  let X := (FCtx.make K T).withRoles K.rbox c
  let g := CG.init K T c
  let find := fun g => dbgTrace "step" fun _ => findAct K T X g
  let t ← IO.monoMsNow
  let result := if mode == "old" then run K T find defaultFuel g else
    match searchJumpWith { semantic := mode == "semantic", cache := mode == "cache" }
        K T (fun (_ : Unit) g => (find g, ())) defaultFuel () g [] [] with
    | .unsat p _ => if p.check K T g then GRes.unsat else .unknown
    | .sat g' => .sat g'
    | .unknown => .unknown
  IO.println s!"{mode}: {match result with | .sat _ => "open graph (not model checked)" | .unsat => "checked refutation" | .unknown => "unknown"}; {(← IO.monoMsNow) - t} ms"
