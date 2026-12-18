import Dali.SH
import Dali.Family

/-!
# Example (v0.2): the family ontology on the new reasoner, plus an ancestry ontology

**Family ontology**: the 8 definitions of v0.1 go into `defs` unchanged. The "yes" answers agree with
v0.1. A "no" answer now comes with **a model of the whole KB**, so "T ⊭ C ⊑ D" is a proved theorem too.

The **ancestry ontology** uses three things v0.1 could not handle:

```
hasParent ⊑ hasAncestor              (role hierarchy, H)
Trans(hasAncestor)                   (transitive role, S)
Person ⊑ ∃hasParent.Person           (cyclic GCI: every person has a parent who is a person, so a model
                                      is either an infinite tree or a graph with a cycle)
∃hasChild.Person ⊑ Parent            (GCI with a complex left-hand side, internalized)
```
-/

namespace Dali.Ancestry
open Dali Concept

/-! ## Family ontology: the v0.1 definitions, put into a KB -/

def familyKB : KB := { defs := Family.T }

open Family in
/-- Every grandmother is a parent (proved by the new reasoner, agreeing with v0.1) -/
theorem grandmother_parent : familyKB.Sub grandmother parent := (isSubK familyKB grandmother parent).sound (by decide)

open Family in
/-- A mother without daughters has no daughter -/
theorem motherNoDaughter_no_daughter : familyKB.Sub (motherNoDaughter ⊓ .ex "hasChild" woman) .bot :=
  (isSubK familyKB (motherNoDaughter ⊓ .ex "hasChild" woman) .bot).sound (by decide)

open Family in
/-- "Every parent is a mother" does not hold: the reasoner returns a counter-model satisfying all
8 definitions, checked by the kernel -/
theorem not_parent_mother : ¬ familyKB.Sub parent mother :=
  (isSubK familyKB parent mother).refute (by decide)

/-! ## Ancestry ontology -/

def person : Concept := "Person"
def noble : Concept := "Noble"
def parent : Concept := "Parent"
def hasParent : Role := "hasParent"
def hasAncestor : Role := "hasAncestor"
def hasChild : Role := "hasChild"

def K : KB where
  gcis := [(person, .ex hasParent person), (.ex hasChild person, parent)]
  rbox := { incl := [(hasParent, hasAncestor)], trans := [hasAncestor] }

/-- If a parent's parent is noble, some ancestor is noble (H + transitivity) -/
theorem grandparent_ancestor :
    K.Sub (.ex hasParent (.ex hasParent noble)) (.ex hasAncestor noble) :=
  (isSubK K _ _).sound (by decide)

/-- If all ancestors are persons, so are the grandparents (the ∀⁺ rule propagates
∀hasAncestor.Person down the chain) -/
theorem all_ancestors_human :
    K.Sub (.all hasAncestor person ⊓ .ex hasParent (.ex hasParent .top)) (.ex hasParent (.ex hasParent person)) :=
  (isSubK K _ _).sound (by decide)

/-- A person cannot have only non-person ancestors (cyclic GCI + role hierarchy) -/
theorem human_has_human_ancestor : K.Sub (person ⊓ .all hasAncestor (∼person)) .bot :=
  (isSubK K _ _).sound (by decide)

/-- Anyone who has a child that is a female person is a parent (GCI with a complex left-hand side) -/
theorem parent_gci : K.Sub (.ex hasChild (person ⊓ "Female")) parent :=
  (isSubK K _ _).sound (by decide)

/-- `Person` is satisfiable: the model is a finite graph with a cycle (blocking folds the infinite
chain of parents back on itself), and the kernel checks that it satisfies every axiom -/
theorem person_sat : K.Sat person := (isSatK K person).witness (by decide)

/-- Having a noble ancestor does not mean having a noble parent: counter-model checked -/
theorem not_ancestor_parent : ¬ K.Sub (.ex hasAncestor noble) (.ex hasParent noble) :=
  (isSubK K _ _).refute (by decide)

/-! Questions for the demo -/
def questions : List (String × Concept × Concept) := [
  ("If a parent's parent is noble, is some ancestor noble?", .ex hasParent (.ex hasParent noble), .ex hasAncestor noble),
  ("If some ancestor is noble, is some parent noble?", .ex hasAncestor noble, .ex hasParent noble),
  ("If all ancestors are persons and there is a grandparent, is the grandparent a person?",
    .all hasAncestor person ⊓ .ex hasParent (.ex hasParent .top), .ex hasParent (.ex hasParent person)),
  ("Is it impossible for a person to have only non-person ancestors? (asks whether this is unsatisfiable)", person ⊓ .all hasAncestor (∼person), .bot),
  ("Is anyone who has a child that is a female person a parent?", .ex hasChild (person ⊓ "Female"), parent),
  ("Is every person a parent?", person, parent)
]

end Dali.Ancestry
