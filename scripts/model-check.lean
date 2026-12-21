import Dali.Classify

/-! Exercise indexed evaluation and classifier shortcuts without external data. -/
open Dali

private def expect (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def sample (n : Nat) : IO Unit := do
  let g : Graph := {
    labels := Array.replicate n ["A"],
    edges := (List.range n).map fun i => (i, "r", (i + 1) % n) }
  let c : Concept := .and (.atLeast 1 "s" (.atom "A")) (.atMost 1 "ri" .top)
  let k : KB := { gcis := [(.top, .all "s" c), (.top, .ex "ri" c)],
                  rbox := { incl := [("r", "s")], inv := [("r", "ri")] } }
  let t ← IO.monoMsNow
  expect (Graph.referenceCheck k g) "invalid fixture"
  let t' ← IO.monoMsNow
  expect (Graph.indexedCheck k g) "valid ring rejected"
  let t'' ← IO.monoMsNow
  let bad := { g with edges := g.edges.drop 1 }
  expect (!(Graph.indexedCheck k bad) && !(Graph.referenceCheck k bad)) "broken ring accepted"
  IO.println s!"{n} nodes: reference {t' - t} ms, indexed {t'' - t'} ms"

def main : IO Unit := do
  let a := Concept.atom "A"
  let b := Concept.atom "B"
  let c := Concept.atom "C"
  let k : KB := { gcis := [(a, .and b c)] }
  let h := classify k ["A", "B", "C"]
  expect (h.stats.satHits ≥ 2 && h.stats.told ≥ 2 && h.unk.isEmpty) "unused cache or told edge"
  expect (h.sub[2]![3]! && !h.sub[3]![2]!) "bad hierarchy"
  expect ((told? { gcis := [(a, .or b c)] } a b).isNone) "disjunction treated as conjunction"
  let some l := CModel.of? k { labels := #[["A", "B", "C", "D"]], edges := [] }
    | throw (IO.userError "invalid positive fixture")
  let some r := CModel.of? k { labels := #[[]], edges := [] }
    | throw (IO.userError "invalid negative fixture")
  expect ((mergeWitness l r a (.atom "D")).isSome) "merge lost a valid witness"
  expect ((mergeWitness l r a b).isNone) "accepted a merge violating a GCI"
  IO.println s!"classification: {repr h.stats}"
  sample 32
  sample 64
