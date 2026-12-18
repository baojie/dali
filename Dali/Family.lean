import Dali.TBox

/-!
# Example: the family ontology

The family ontology from the textbook (Baader et al., *The Description Logic Handbook*, ch. 2).
Primitive concepts `Person` and `Female`, roles `hasChild` and `hasHusband`; everything else is defined.

Every theorem below is **computed by the reasoner and checked by the Lean kernel**: `decide` hands
`isSubT … |>.isYes = true` to the kernel to evaluate, and `SubVerdictT.sound` turns it into a
mathematical statement about all interpretations.
-/

namespace Dali.Family
open Dali Concept

def person : Concept := "Person"
def female : Concept := "Female"
def woman : Concept := "Woman"
def man : Concept := "Man"
def mother : Concept := "Mother"
def father : Concept := "Father"
def parent : Concept := "Parent"
def grandmother : Concept := "Grandmother"
def motherNoDaughter : Concept := "MotherWithoutDaughter"
def wife : Concept := "Wife"

def T : TBox := [
  ("Woman",       person ⊓ female),
  ("Man",         person ⊓ ∼woman),
  ("Mother",      woman ⊓ .ex "hasChild" person),
  ("Father",      man ⊓ .ex "hasChild" person),
  ("Parent",      father ⊔ mother),
  ("Grandmother", mother ⊓ .ex "hasChild" parent),
  ("MotherWithoutDaughter", mother ⊓ .all "hasChild" (∼woman)),
  ("Wife",        woman ⊓ .ex "hasHusband" man)
]

/-- Every grandmother is a parent -/
theorem grandmother_parent : SubsumesT T grandmother parent := (isSubT T grandmother parent).sound (by decide)

/-- Every grandmother is a woman -/
theorem grandmother_woman : SubsumesT T grandmother woman := (isSubT T grandmother woman).sound (by decide)

/-- Nobody is both a man and a woman -/
theorem man_woman_disjoint : SubsumesT T (man ⊓ woman) .bot := (isSubT T (man ⊓ woman) .bot).sound (by decide)

/-- A mother without daughters has no daughter -/
theorem motherNoDaughter_no_daughter : SubsumesT T (motherNoDaughter ⊓ .ex "hasChild" woman) .bot :=
  (isSubT T (motherNoDaughter ⊓ .ex "hasChild" woman) .bot).sound (by decide)

/-- Fathers and mothers are disjoint -/
theorem father_mother_disjoint : SubsumesT T (father ⊓ mother) .bot := (isSubT T (father ⊓ mother) .bot).sound (by decide)

/-- Interaction of ∀ and ∃: all children are women and some child is a person ⇒ some child is a woman
(holds even without the TBox) -/
theorem all_ex : Subsumes (.all "hasChild" woman ⊓ .ex "hasChild" person) (.ex "hasChild" (woman ⊓ person)) :=
  (isSub (.all "hasChild" woman ⊓ .ex "hasChild" person) (.ex "hasChild" (woman ⊓ person))).sound (by decide)

/-! Questions for the demo: (question, concept C, concept D), asking whether C ⊑ D holds -/
def questions : List (String × Concept × Concept) := [
  ("Is every grandmother a parent?", grandmother, parent),
  ("Is every grandmother a woman?", grandmother, woman),
  ("Is every parent a mother?", parent, mother),
  ("Is every wife a mother?", wife, mother),
  ("Are men and women disjoint (nobody is both)?", man ⊓ woman, .bot),
  ("Does a mother without daughters really have no daughter?", motherNoDaughter ⊓ .ex "hasChild" woman, .bot),
  ("If some child is a man and some child is a woman, is some child both a man and a woman?",
    .ex "hasChild" man ⊓ .ex "hasChild" woman, .ex "hasChild" (man ⊓ woman)),
  ("If all children are female and some child is a person, must some child be a woman?",
    .all "hasChild" female ⊓ .ex "hasChild" person, .ex "hasChild" woman)
]

end Dali.Family
