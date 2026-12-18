import Dali
open Dali

def ask (K : KB) (qs : List (String × Concept × Concept))
    (sub : (K : KB) → (c d : Concept) → KSubVerdict K c d := fun K c d => isSubK K c d) : IO Unit := do
  for (q, c, d) in qs do
    IO.println s!"Q: {q}"
    IO.println s!"    {c} ⊑ {d}"
    match sub K c d with
    | .yes _ => IO.println "A: Yes (proved: holds in every interpretation that satisfies the knowledge base)"
    | .no g root _ =>
      IO.println s!"A: No. Counter-model (satisfies every axiom of the knowledge base; x{root} is in the left-hand concept but not the right):"
      for l in g.render "    " do IO.println l
    | .unknown why => IO.println s!"A: Unknown ({why})"
    IO.println ""

def main : IO Unit := do
  IO.println "══ 1. Family ontology (definitional TBox, DL Handbook ch. 2) ══"
  for (a, c) in Family.T do
    IO.println s!"  {a} ≡ {c}"
  IO.println ""
  ask Ancestry.familyKB Family.questions
  IO.println "══ 2. Ancestry ontology (cyclic GCI, role hierarchy, transitive role) ══"
  for (c, d) in Ancestry.K.gcis do
    IO.println s!"  {c} ⊑ {d}"
  for (r, s) in Ancestry.K.rbox.incl do
    IO.println s!"  {r} ⊑ {s}"
  for t in Ancestry.K.rbox.trans do
    IO.println s!"  Trans({t})"
  IO.println ""
  IO.println "Q: Is Person satisfiable?"
  match isSatK Ancestry.K Ancestry.person with
  | .sat g root _ =>
    IO.println s!"A: Satisfiable. Model (a finite graph, x{root} is a Person; blocking folds the infinite chain of parents into a cycle):"
    for l in g.render "    " do IO.println l
  | .unsat _ => IO.println "A: Unsatisfiable"
  | .unknown why => IO.println s!"A: Unknown ({why})"
  IO.println ""
  ask Ancestry.K Ancestry.questions
  IO.println "══ 3. Ancestry ontology with inverse roles (v0.3, SHI) ══"
  for (r, s) in Kin.K.rbox.inv do
    IO.println s!"  {r} ≡ {s}⁻"
  IO.println ""
  ask Kin.K Kin.questions (fun K c d => isSubI K c d)
  IO.println "══ 4. Adding number restrictions (v0.4, SHIQ) ══"
  IO.println "  Person ⊑ ≤2 hasParent.⊤"
  IO.println "  Male ⊓ Female ⊑ ⊥"
  IO.println ""
  ask Kin.KQ Kin.questionsQ (fun K c d => isSubI K c d)
  IO.println "══ 5. Adding individuals (v0.5, SHOIQ) ══"
  IO.println "  Alan hasChild Bob; Bob : Person ⊓ Noble; Alan : ≤1 hasChild.⊤; Alan hasChild Carl"
  IO.println "  Dan : Person; Dan hasParent Ed, Fred; Ed and Fred are both male and not the same person (question 6 drops this last fact)"
  IO.println ""
  for (K, q, c, d) in ABox.questions do ask K [(q, c, d)] (fun K c d => isSubI K c d)
