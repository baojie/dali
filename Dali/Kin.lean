import Dali.SHI
import Dali.Ancestry

/-!
# Example (v0.3, v0.4): the ancestry ontology with inverse roles, then number restrictions

On top of the v0.2 ancestry ontology, declare two pairs of inverses:

```
hasChild ≡ hasParent⁻
hasDescendant ≡ hasAncestor⁻
```

In v0.2, `hasChild` and `hasParent` were two unrelated role names: the reasoner did not know that
x hasChild y means y hasParent x. Now it does, and everything below needs inverse roles: a ∀hasParent.D
on a child node has to propagate back to its parent node.
-/

namespace Dali.Kin
open Dali Concept Ancestry

def hasDescendant : Role := "hasDescendant"

def K : KB where
  gcis := Ancestry.K.gcis
  rbox := { Ancestry.K.rbox with inv := [(hasChild, hasParent), (hasDescendant, hasAncestor)] }

/-- If one has a child whose parents are all noble, one is noble (∀ propagates to the parent node) -/
theorem child_parents_noble : K.Sub (.ex hasChild (.all hasParent noble)) noble :=
  (isSubI K _ _ (memo := false)).sound (by decide)

/-- If one has a grandchild whose ancestors are all noble, one is noble (inverse role + role hierarchy
+ transitivity: ∀⁺ propagates two levels up) -/
theorem grandchild_ancestors_noble :
    K.Sub (.ex hasChild (.ex hasChild (.all hasAncestor noble))) noble :=
  (isSubI K _ _ (memo := false)).sound (by decide)

/-- A child's child is a descendant: hasChild(x, y) → hasParent(y, x) → hasAncestor(y, x) →
hasDescendant(x, y), then transitivity -/
theorem grandchild_descendant : K.Sub (.ex hasChild (.ex hasChild person)) (.ex hasDescendant person) :=
  (isSubI K _ _ (memo := false)).sound (by decide)

/-- "Anyone with a noble child is noble" does not hold: counter-model checked -/
theorem not_child_noble : ¬ K.Sub (.ex hasChild noble) noble :=
  (isSubI K _ _ (memo := false)).refute (by decide)

/-- The v0.2 reasoner ignores inverse roles and cannot prove the same question (the model check fails,
so all it can say is unknown) -/
example : (isSubK K (.ex hasChild (.all hasParent noble)) noble).isYes = false := by decide

/-! ## Number restrictions (v0.4, SHIQ)

Three more axioms: a person has at most two parents, Male and Female are disjoint, a father is a male
parent.
-/

def male : Concept := "Male"
def female : Concept := "Female"

def KQ : KB where
  gcis := K.gcis ++ [(person, .atMost 2 hasParent .top), (male ⊓ female, .bot)]
  rbox := K.rbox

/-- A person cannot have three distinct parents -/
theorem no_three_parents : KQ.Sub (person ⊓ .atLeast 3 hasParent .top) .bot :=
  (isSubI KQ _ _ (memo := false)).sound (by decide +kernel)

/-- With a male parent and a female parent, one has at least two parents (Male and Female are
disjoint, so the two parents cannot be the same) -/
theorem father_mother_two : KQ.Sub (.ex hasParent male ⊓ .ex hasParent female) (.atLeast 2 hasParent .top) :=
  (isSubI KQ _ _ (memo := false)).sound (by decide +kernel)

/-- With only one child, a male child and a noble child, that child is a male noble (the ≤ rule merges
the two children) -/
theorem only_child_merge :
    KQ.Sub (.atMost 1 hasChild .top ⊓ .ex hasChild male ⊓ .ex hasChild noble) (.ex hasChild (male ⊓ noble)) :=
  (isSubI KQ _ _ (memo := false)).sound (by decide +kernel)

/-- Only child: if a parent has only one child and that child is noble, nobody who is not noble can
be that parent's child (inverse role + number restriction) -/
theorem only_child_inverse :
    KQ.Sub (∼noble ⊓ .ex hasParent (.atMost 1 hasChild .top ⊓ .ex hasChild noble)) .bot :=
  (isSubI KQ _ _ (memo := false)).sound (by decide +kernel)

/-- "Two children means two daughters" does not hold: counter-model checked -/
theorem not_two_daughters : ¬ KQ.Sub (.atLeast 2 hasChild person) (.atLeast 2 hasChild female) :=
  (isSubI KQ _ _ (memo := false)).refute (by decide +kernel)

def questionsQ : List (String × Concept × Concept) := [
  ("Is it impossible for a person to have three distinct parents? (asks whether this is unsatisfiable)",
    person ⊓ .atLeast 3 hasParent .top, .bot),
  ("With a male parent and a female parent, does one have at least two parents?",
    .ex hasParent male ⊓ .ex hasParent female, .atLeast 2 hasParent .top),
  ("With only one child, a male child and a noble child, is that child a male noble?",
    .atMost 1 hasChild .top ⊓ .ex hasChild male ⊓ .ex hasChild noble, .ex hasChild (male ⊓ noble)),
  ("If a parent has only one child and that child is noble, is it impossible for a non-noble to be their child? (asks whether this is unsatisfiable)",
    ∼noble ⊓ .ex hasParent (.atMost 1 hasChild .top ⊓ .ex hasChild noble), .bot),
  ("With two children who are persons, does one have two daughters?", .atLeast 2 hasChild person, .atLeast 2 hasChild female)
]

def questions : List (String × Concept × Concept) := [
  ("If one has a child whose parents are all noble, is one noble?", .ex hasChild (.all hasParent noble), noble),
  ("If one has a grandchild whose ancestors are all noble, is one noble?",
    .ex hasChild (.ex hasChild (.all hasAncestor noble)), noble),
  ("If a child's child is a person, is some descendant a person?", .ex hasChild (.ex hasChild person), .ex hasDescendant person),
  ("If some child is noble, is one noble?", .ex hasChild noble, noble),
  ("Does every person have a child?", person, .ex hasChild .top)
]

end Dali.Kin
