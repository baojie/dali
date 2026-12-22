import Dali.Kin

/-!
# Example (v0.5): adding individuals

On a small TBox (inverse roles, "a person has at most two parents", "Male and Female are disjoint"),
add two sets of individuals:

```
A1: Alan hasChild Bob    Bob : Person ⊓ Noble    Alan : ≤1 hasChild.⊤    Alan hasChild Carl
A2: Dan : Person    Dan hasParent Ed    Dan hasParent Fred    Ed : Male    Fred : Male    Ed : ¬{Fred}
```

Nominals {a} let the TBox mention individuals directly, so an ABox is just a few more GCIs.
-/

namespace Dali.ABox
open Dali Concept Ancestry Kin

/-- The small TBox for the individual examples:

- ∃hasChild.Person ⊑ Parent: whoever has a child who is a person is a parent;
- Male ⊓ Female ⊑ ⊥: Male and Female are disjoint;
- Person ⊑ ≤2 hasParent.⊤: a person has at most two parents.

The first two have complex left-hand sides. Until v0.5 they were internalized as disjunctions on
every node, and the examples below had to be stated with the hand-rewritten equivalents
Person ⊑ ∀hasParent.Parent and Male ⊑ ¬Female, or the kernel needed 78 s and 7.5 GB (and before
nominal absorption, more than 200 GB without finishing). Since v0.6 the reasoner absorbs them
itself (`KB.absorb`): role absorption turns the first into Person ⊑ ∀hasParent.Parent, and the
second becomes Male ⊑ ¬Female. -/
def T : KB where
  gcis := [(.ex hasChild person, parent), (male ⊓ female, .bot), (person, .atMost 2 hasParent .top)]
  rbox := { inv := [(hasChild, hasParent)] }

/-- Alan has children Bob and Carl, and only one child; Bob is a person and a noble -/
def A1 : KB :=
  (((T.rel "Alan" hasChild "Bob").inst "Bob" (person ⊓ noble)).inst "Alan" (.atMost 1 hasChild .top)).rel
    "Alan" hasChild "Carl"

/-- Dan is a person whose parents are Ed and Fred; both are male, and they are not the same person.
OWL does not assume that different names denote different individuals, so "Ed ≠ Fred" must be stated
explicitly: {Ed} ⊑ ¬{Fred} -/
def A2 : KB :=
  (((((T.inst "Dan" person).rel "Dan" hasParent "Ed").rel "Dan" hasParent "Fred").inst "Ed" male).inst
    "Fred" male).inst "Ed" (∼(.nom "Fred"))

/-- Without "Ed ≠ Fred", the two may be the same person, and Dan can still have a second parent who
is not male -/
def A2' : KB :=
  ((((T.inst "Dan" person).rel "Dan" hasParent "Ed").rel "Dan" hasParent "Fred").inst "Ed" male).inst "Fred" male

/-- Alan is among Bob's parents (inverse role: Alan hasChild Bob) -/
theorem bob_parent_alan : A1.Sub (.nom "Bob") (.ex hasParent (.nom "Alan")) :=
  (isSubI A1 _ _ (memo := false)).sound (by decide +kernel)

/-- Alan is a parent (Bob is a person, and every parent of a person is a Parent) -/
theorem alan_parent : A1.Sub (.nom "Alan") parent :=
  (isSubI A1 _ _ (memo := false)).sound (by decide +kernel)

/-- Alan has only one child and Carl is also his child, so Carl is Bob and hence noble -/
theorem carl_noble : A1.Sub (.nom "Carl") noble :=
  (isSubI A1 _ _ (memo := false)).sound (by decide +kernel)

/-- Alan is not necessarily noble: counter-model checked -/
theorem alan_not_noble : ¬ A1.Sub (.nom "Alan") noble :=
  (isSubI A1 _ _ (memo := false)).refute (by decide +kernel)

/-- Dan's two parents Ed and Fred are both male and not the same person; a person has at most two
parents, so all of Dan's parents are male -/
theorem dan_parents_male : A2.Sub (.nom "Dan") (.all hasParent male) :=
  (isSubI A2 _ _ (memo := false)).sound (by decide +kernel)

/-- Without Ed ≠ Fred this no longer holds: in the counter-model the two are the same element -/
theorem dan_needs_distinct : ¬ A2'.Sub (.nom "Dan") (.all hasParent male) :=
  (isSubI A2' _ _ (memo := false)).refute (by decide +kernel)

/-- The knowledge base is consistent: it has a model, checked -/
theorem consistent : A2.Sat .top := (isSatI A2 .top (memo := false)).witness (by decide +kernel)

/-- Adding "Ed is female" makes it inconsistent -/
theorem inconsistent : ¬ (A2.inst "Ed" female).Sat .top :=
  (isSatI (A2.inst "Ed" female) .top (memo := false)).sound (by decide +kernel)

def questions : List (KB × String × Concept × Concept) := [
  (A1, "Is Alan among Bob's parents?", .nom "Bob", .ex hasParent (.nom "Alan")),
  (A1, "Is Alan a parent?", .nom "Alan", parent),
  (A1, "Is Carl noble?", .nom "Carl", noble),
  (A1, "Is Alan noble?", .nom "Alan", noble),
  (A2, "Are all of Dan's parents male?", .nom "Dan", .all hasParent male),
  (A2', "Without Ed ≠ Fred, are all of Dan's parents still male?", .nom "Dan", .all hasParent male),
  (A2, "Is Ed necessarily not female? (yes, so adding \"Ed is female\" would be inconsistent)", .nom "Ed", ∼female)
]

end Dali.ABox
