/-!
# Syntax of ALC

ALC (Attributive Language with Complements) is the most basic description logic; SROIQ, the logic
behind OWL 2 DL, is obtained from it by adding features (role hierarchies, inverse roles, number
restrictions, nominals, ...).

ALC has only eight concept constructors: ⊤, ⊥, atomic concepts, negation ¬, conjunction ⊓,
disjunction ⊔, existential restriction ∃r.C, and universal restriction ∀r.C.
v0.4 adds the qualified number restrictions ≥n r.C and ≤n r.C (the Q in description logic names).
Atomic concept names and role names are plain strings, so they can be written directly, e.g.
`"Female"`, `"hasChild"`.
-/

namespace ALC

/-- A role name (an object property in OWL) -/
abbrev Role := String

inductive Concept where
  | top                          -- ⊤, owl:Thing
  | bot                          -- ⊥, owl:Nothing
  | atom (a : String)            -- atomic concept A
  | neg (c : Concept)            -- ¬C
  | and (c d : Concept)          -- C ⊓ D
  | or (c d : Concept)           -- C ⊔ D
  | ex (r : Role) (c : Concept)  -- ∃r.C, owl:someValuesFrom
  | all (r : Role) (c : Concept) -- ∀r.C, owl:allValuesFrom
  | atLeast (n : Nat) (r : Role) (c : Concept) -- ≥n r.C, owl:minQualifiedCardinality (v0.4)
  | atMost (n : Nat) (r : Role) (c : Concept)  -- ≤n r.C, owl:maxQualifiedCardinality (v0.4)
  deriving DecidableEq, Repr, Inhabited

namespace Concept

instance : Coe String Concept := ⟨atom⟩

/-- Conjunction -/ scoped infixl:70 " ⊓ " => Concept.and
/-- Disjunction -/ scoped infixl:65 " ⊔ " => Concept.or
/-- Negation -/ scoped prefix:max "∼" => Concept.neg

/-- The size of a concept (number of constructors), used to set the reasoner's fuel -/
def size : Concept → Nat
  | top | bot | atom _ => 1
  | neg c | ex _ c | all _ c | atLeast _ _ c | atMost _ _ c => c.size + 1
  | and c d | or c d => c.size + d.size + 1

/-- Pretty-printing; with `paren = true`, compound conjunctions and disjunctions are parenthesized -/
def toStrP (paren : Bool) : Concept → String
  | top => "⊤"
  | bot => "⊥"
  | atom a => a
  | neg c => "¬" ++ c.toStrP true
  | and c d => let s := c.toStrP true ++ " ⊓ " ++ d.toStrP true; if paren then "(" ++ s ++ ")" else s
  | or c d => let s := c.toStrP true ++ " ⊔ " ++ d.toStrP true; if paren then "(" ++ s ++ ")" else s
  | ex r c => "∃" ++ r ++ "." ++ c.toStrP true
  | all r c => "∀" ++ r ++ "." ++ c.toStrP true
  | atLeast n r c => s!"≥{n} " ++ r ++ "." ++ c.toStrP true
  | atMost n r c => s!"≤{n} " ++ r ++ "." ++ c.toStrP true

def toStr : Concept → String := toStrP false

/-- No number restrictions (the v0.1 tree models accept only such concepts) -/
def qfree : Concept → Bool
  | top | bot | atom _ => true
  | neg c | ex _ c | all _ c => c.qfree
  | and c d | or c d => c.qfree && d.qfree
  | atLeast .. | atMost .. => false

instance : ToString Concept := ⟨toStr⟩

end Concept

end ALC
