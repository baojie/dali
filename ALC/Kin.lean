import ALC.SHI
import ALC.Ancestry

/-!
# Example (v0.3): the ancestry ontology with inverse roles

On top of the v0.2 ancestry ontology, declare two pairs of inverses:

```
hasChild ≡ hasParent⁻
hasDescendant ≡ hasAncestor⁻
```

In v0.2, `hasChild` and `hasParent` were two unrelated role names: the reasoner did not know that
x hasChild y means y hasParent x. Now it does, and everything below needs inverse roles: a ∀hasParent.D
on a child node has to propagate back to its parent node.
-/

namespace ALC.Kin
open ALC Concept Ancestry

def hasDescendant : Role := "hasDescendant"

def K : KB where
  gcis := Ancestry.K.gcis
  rbox := { Ancestry.K.rbox with inv := [(hasChild, hasParent), (hasDescendant, hasAncestor)] }

/-- If one has a child whose parents are all noble, one is noble (∀ propagates to the parent node) -/
theorem child_parents_noble : K.Sub (.ex hasChild (.all hasParent noble)) noble :=
  (isSubI K _ _).sound (by decide)

/-- If one has a grandchild whose ancestors are all noble, one is noble (inverse role + role hierarchy
+ transitivity: ∀⁺ propagates two levels up) -/
theorem grandchild_ancestors_noble :
    K.Sub (.ex hasChild (.ex hasChild (.all hasAncestor noble))) noble :=
  (isSubI K _ _).sound (by decide)

/-- A child's child is a descendant: hasChild(x, y) → hasParent(y, x) → hasAncestor(y, x) →
hasDescendant(x, y), then transitivity -/
theorem grandchild_descendant : K.Sub (.ex hasChild (.ex hasChild person)) (.ex hasDescendant person) :=
  (isSubI K _ _).sound (by decide)

/-- "Anyone with a noble child is noble" does not hold: counter-model checked -/
theorem not_child_noble : ¬ K.Sub (.ex hasChild noble) noble :=
  (isSubI K _ _).refute (by decide)

/-- The v0.2 reasoner ignores inverse roles and cannot prove the same question (the model check fails,
so all it can say is unknown) -/
example : (isSubK K (.ex hasChild (.all hasParent noble)) noble).isYes = false := by decide

def questions : List (String × Concept × Concept) := [
  ("If one has a child whose parents are all noble, is one noble?", .ex hasChild (.all hasParent noble), noble),
  ("If one has a grandchild whose ancestors are all noble, is one noble?",
    .ex hasChild (.ex hasChild (.all hasAncestor noble)), noble),
  ("If a child's child is a person, is some descendant a person?", .ex hasChild (.ex hasChild person), .ex hasDescendant person),
  ("If some child is noble, is one noble?", .ex hasChild noble, noble),
  ("Does every person have a child?", person, .ex hasChild .top)
]

end ALC.Kin
