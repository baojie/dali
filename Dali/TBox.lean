import Dali.Tableau

/-!
# Definitorial TBoxes: A ≡ C

The most common axioms in ontologies are definitions, such as "Mother ≡ Woman ⊓ ∃hasChild.Person".
When the TBox is acyclic, repeatedly replacing defined names by their definitions (unfolding)
reduces reasoning w.r.t. the TBox to reasoning without a TBox.

- `unfold_sem`: in any interpretation satisfying the TBox, unfolding preserves semantics.
- `isSubT`: decides subsumption w.r.t. a TBox. A "yes" answer carries a proof of `SubsumesT`;
  a "no" answer gives a counter-model for the unfolded concepts.

Not done yet: general TBoxes (axioms of the form C ⊑ D, cyclic definitions) need blocking and are
left for the next version.
-/

namespace Dali
open Concept

/-- A definitorial TBox: each entry (A, C) stands for A ≡ C -/
abbrev TBox := List (String × Concept)

/-- Interpretation I satisfies the TBox -/
def ModelsT (I : Interp) (T : TBox) : Prop := ∀ p ∈ T, ∀ x, I.conc p.1 x ↔ p.2.sem I x

/-- Subsumption w.r.t. a TBox: in every interpretation satisfying T, the extension of C is contained in that of D -/
def SubsumesT (T : TBox) (c d : Concept) : Prop :=
  ∀ I, ModelsT I T → ∀ x : I.Δ, c.sem I x → d.sem I x

/-- Unfold one level: replace each defined name by its definition -/
def unfold1 (T : TBox) : Concept → Concept
  | .atom a => (T.lookup a).getD (.atom a)
  | .neg c => .neg (unfold1 T c)
  | .and c d => .and (unfold1 T c) (unfold1 T d)
  | .or c d => .or (unfold1 T c) (unfold1 T d)
  | .ex r c => .ex r (unfold1 T c)
  | .all r c => .all r (unfold1 T c)
  | .atLeast n r c => .atLeast n r (unfold1 T c)
  | .atMost n r c => .atMost n r (unfold1 T c)
  | c => c

/-- Unfold n levels. For an acyclic TBox, n = the number of definitions unfolds completely -/
def unfold (T : TBox) : Nat → Concept → Concept
  | 0, c => c
  | n+1, c => unfold T n (unfold1 T c)

theorem lookup_mem {T : TBox} {a c} (h : T.lookup a = some c) : (a, c) ∈ T := by
  induction T with
  | nil => simp [List.lookup] at h
  | cons p T ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.lookup] at h
    split at h
    · rename_i hk; simp at hk h; subst hk; subst h; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem unfold1_sem {I : Interp} {T : TBox} (hI : ModelsT I T) (c : Concept) :
    ∀ x, (unfold1 T c).sem I x ↔ c.sem I x := by
  induction c with
  | atom a =>
    intro x
    cases h : T.lookup a with
    | none => simp [unfold1, h]
    | some d => simp only [unfold1, h, Option.getD_some, sem]; exact (hI _ (lookup_mem h) x).symm
  | top => intro x; simp [unfold1]
  | bot => intro x; simp [unfold1]
  | neg c ih => intro x; simp [unfold1, sem, ih]
  | and c d ihc ihd => intro x; simp [unfold1, sem, ihc, ihd]
  | or c d ihc ihd => intro x; simp [unfold1, sem, ihc, ihd]
  | ex r c ih => intro x; simp [unfold1, sem, ih]
  | all r c ih => intro x; simp [unfold1, sem, ih]
  | atLeast n r c ih => intro x; simp [unfold1, sem, ih]
  | atMost n r c ih => intro x; simp [unfold1, sem, ih]
  | nom a => intro x; simp [unfold1]
  | self r => intro x; simp [unfold1]
  | data a => intro x; simp [unfold1]

theorem unfold_sem {I : Interp} {T : TBox} (hI : ModelsT I T) :
    ∀ (n : Nat) (c : Concept) (x : I.Δ), (unfold T n c).sem I x ↔ c.sem I x := by
  intro n; induction n with
  | zero => intro c x; rfl
  | succ n ih => intro c x; simp only [unfold, ih, unfold1_sem hI]

def unfoldAll (T : TBox) (c : Concept) : Concept := unfold T T.length c

inductive SubVerdictT (T : TBox) (c d : Concept) where
  | yes (h : SubsumesT T c d)
  /-- Counterexample: a model in which the unfolded c holds and the unfolded d does not -/
  | no (m : Model) (h : ¬ Subsumes (unfoldAll T c) (unfoldAll T d))
  | unknown (why : String)

def isSubT (T : TBox) (c d : Concept) : SubVerdictT T c d :=
  match isSub (unfoldAll T c) (unfoldAll T d) with
  | .yes h => .yes fun I hI x hc =>
      (unfold_sem hI _ d x).1 (h I x ((unfold_sem hI _ c x).2 hc))
  | .no m h => .no m h
  | .unknown why => .unknown why

def SubVerdictT.isYes {T c d} : SubVerdictT T c d → Bool | .yes _ => true | _ => false

theorem SubVerdictT.sound {T c d} (v : SubVerdictT T c d) (h : v.isYes = true) : SubsumesT T c d := by
  cases v with
  | yes h' => exact h'
  | _ => simp [isYes] at h

/-- Unsatisfiability w.r.t. a TBox: C ⊑ ⊥ -/
def isUnsatT (T : TBox) (c : Concept) : SubVerdictT T c .bot := isSubT T c .bot

end Dali
