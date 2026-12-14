import ALC
open ALC ALC.Family

/-- Label a node with its primitive concepts, plus the TBox names whose definitions hold there -/
def label (T : TBox) (m : Model) : List String :=
  m.atoms ++ (T.filter fun (_, c) => m.holds (unfoldAll T c)).map (·.1)

def main : IO Unit := do
  IO.println "Family ontology (TBox):"
  for (a, c) in T do
    IO.println s!"  {a} ≡ {c}"
  IO.println ""
  for (q, c, d) in questions do
    IO.println s!"Q: {q}"
    IO.println s!"    {c} ⊑ {d}"
    match isSubT T c d with
    | .yes _ => IO.println "A: Yes (proved: holds in every interpretation that satisfies the TBox)"
    | .no m _ =>
      IO.println "A: No. Counter-model (the root node x is in the left-hand concept but not the right):"
      for l in m.render (label T) "    " do IO.println l
    | .unknown why => IO.println s!"A: Unknown ({why})"
    IO.println ""
