import Dali.SHI
import Dali.Told

/-! Entailment of a conjunction of OWL axioms. ABox assertions, domain, range and
functionality are GCIs. Inverse equality uses two reverse inclusions. -/

namespace Dali
open Concept

namespace Entail

inductive Goal where
  | sub (c d : Concept)
  | incl (r s : Role)
  | reverse (r s : Role)
  | trans (r : Role)
  | chain (rs : List Role) (t : Role)
  | disj (r s : Role)
  deriving Repr

def Goal.holds (I : Interp) : Goal → Prop
  | .sub c d => ∀ x, c.sem I x → d.sem I x
  | .incl r s => ∀ x y, I.role r x y → I.role s x y
  | .reverse r s => ∀ x y, I.role r x y → I.role s y x
  | .trans r => ∀ x y z, I.role r x y → I.role r y z → I.role r x z
  | .chain rs t => ∀ x y, KB.Path I.role rs x y → I.role t x y
  | .disj r s => ∀ x y, I.role r x y → ¬ I.role s x y

def Entails (K : KB) (gs : List Goal) : Prop :=
  ∀ I, K.Models I → ∀ g ∈ gs, g.holds I

/-- ∃r₁.….∃rₙ.C -/
def exPath : List Role → Concept → Concept
  | [], c => c
  | r :: rs, c => .ex r (exPath rs c)

theorem exPath_sem (I : Interp) (c : Concept) : ∀ rs x,
    (exPath rs c).sem I x ↔ ∃ y, KB.Path I.role rs x y ∧ c.sem I y := by
  intro rs
  induction rs with
  | nil => intro x; simp [exPath, KB.Path]
  | cons r rs ih =>
    intro x
    simp only [exPath, sem, ih, KB.Path]
    exact ⟨fun ⟨z, hz, y, hy, hc⟩ => ⟨y, ⟨z, hz, hy⟩, hc⟩, fun ⟨y, ⟨z, hz, hy⟩, hc⟩ => ⟨z, hz, y, hy, hc⟩⟩

/-- Name one endpoint of a missing edge. No unique name assumption. -/
def violation (a : String) : Goal → Concept
  | .sub c d => c ⊓ ∼d
  | .incl r s => .ex r (.nom a) ⊓ ∼(.ex s (.nom a))
  | .reverse r s => .nom a ⊓ .ex r (∼(.ex s (.nom a)))
  | .trans r => .ex r (.ex r (.nom a)) ⊓ ∼(.ex r (.nom a))
  | .chain rs t => exPath rs (.nom a) ⊓ ∼(.ex t (.nom a))
  | .disj r s => .ex r (.nom a) ⊓ .ex s (.nom a)

theorem refute {K : KB} {g : Goal} {a : String}
    (h : K.Sat (violation a g)) : ¬ ∀ I, K.Models I → g.holds I := by
  rintro hh
  obtain ⟨I, hi, x, hx⟩ := h
  specialize hh I hi
  cases g <;> simp only [violation, Goal.holds, sem, exPath_sem] at hx hh
  · exact hx.2 (hh x hx.1)
  · obtain ⟨⟨y, r, n⟩, f⟩ := hx
    exact f ⟨y, hh x y r, n⟩
  · obtain ⟨n, y, r, f⟩ := hx
    exact f ⟨x, hh x y r, n⟩
  · obtain ⟨⟨y, r, z, s, n⟩, f⟩ := hx
    exact f ⟨z, hh x y z r s, n⟩
  · obtain ⟨⟨y, p, n⟩, f⟩ := hx
    exact f ⟨y, hh x y p, n⟩
  · obtain ⟨⟨y, r, n⟩, z, s, m⟩ := hx
    obtain ⟨u, _, hu⟩ := hi.2.2.2.1 a
    rw [hu y n] at r; rw [hu z m] at s
    exact hh x u r s

private def nameAt (I : Interp) (a : String) (y : I.Δ) : Interp :=
  { I with nm := fun b x => if b = a then x = y else I.nm b x }

private theorem unchanged (I : Interp) (a : String) (y : I.Δ) (c : Concept)
    (h : a ∉ c.noms) (x : I.Δ) : c.sem (nameAt I a y) x ↔ c.sem I x := by
  induction c generalizing x <;> simp only [noms, List.mem_append, not_or] at h
  case nom b =>
    have ne : b ≠ a := by simpa [eq_comm] using h
    simp [sem, nameAt, ne]
  all_goals simp_all [sem, nameAt]
  all_goals rfl

private theorem rename {K : KB} {I : Interp} {a : String} (hi : K.Models I)
    (ha : a ∉ K.nomsWith .top) (y : I.Δ) : K.Models (nameAt I a y) := by
  simp only [KB.nomsWith, List.mem_eraseDups, List.mem_append, not_or,
    List.mem_flatMap, not_exists, not_and] at ha
  refine ⟨?_, ?_, hi.2.2.1, ?_, hi.2.2.2.2⟩
  · intro p hp x
    exact (hi.1 p hp x).trans (unchanged I a y p.2 (ha.1.2 p hp) x).symm
  · intro p hp x hc
    exact (unchanged I a y p.2 (ha.2 p hp).2 x).2
      (hi.2.1 p hp x ((unchanged I a y p.1 (ha.2 p hp).1 x).1 hc))
  · intro b
    by_cases e : b = a
    · exact ⟨y, by simp [nameAt, e], by simp [nameAt, e]⟩
    · simpa [nameAt, e] using hi.2.2.2.1 b

/-- The fresh name is needed only for proving role axioms from unsatisfiability. -/
theorem sound {K : KB} {a : String} {g : Goal} (ha : a ∉ K.nomsWith .top)
    (h : ¬ K.Sat (violation a g)) : ∀ I, K.Models I → g.holds I := by
  intro I hi
  cases g with
  | sub c d => exact (KB.sub_iff K c d).2 h I hi
  | incl r s =>
    intro x y rxy
    apply Classical.byContradiction
    intro f
    apply h
    refine ⟨_, rename hi ha y, x, ?_⟩
    simp [violation, sem, nameAt, rxy, f]
  | reverse r s =>
    intro x y rxy
    apply Classical.byContradiction
    intro f
    apply h
    refine ⟨_, rename hi ha x, x, ?_⟩
    simp [violation, sem, nameAt]
    exact ⟨y, rxy, f⟩
  | trans r =>
    intro x y z rxy ryz
    apply Classical.byContradiction
    intro f
    apply h
    refine ⟨_, rename hi ha z, x, ?_⟩
    simp [violation, sem, nameAt, f]
    exact ⟨y, rxy, ryz⟩
  | chain rs t =>
    intro x y hp
    apply Classical.byContradiction
    intro f
    apply h
    refine ⟨_, rename hi ha y, x, (exPath_sem _ _ _ _).2 ⟨y, hp, ?_⟩, ?_⟩ <;>
      simp [sem, nameAt, f]
  | disj r s =>
    intro x y hr hs
    apply h
    refine ⟨_, rename hi ha y, x, ?_⟩
    simp [violation, sem, nameAt, hr, hs]

/-- The negative certificate identifies both the failed conjunct and its witness. -/
structure Counterexample (K : KB) (gs : List Goal) where
  graph : Graph
  root : Nat
  goal : Goal
  member : goal ∈ gs
  model : Graph.check K graph = true
  valid : root < graph.n
  witness : graph.holds K.rbox (violation "" goal) root = true

theorem Counterexample.refutes {K : KB} {gs : List Goal} (m : Counterexample K gs) :
    ¬ Entails K gs := by
  intro h
  have sat : K.Sat (violation "" m.goal) :=
    ⟨_, Graph.check_sound K m.graph m.model, ⟨m.root, m.valid⟩,
      (Graph.holds_iff _ _ _ ⟨m.root, m.valid⟩).1 m.witness⟩
  exact refute sat fun I hi => h I hi m.goal m.member

private def Counterexample.weaken {K : KB} {gs : List Goal} (g : Goal)
    (m : Counterexample K gs) : Counterexample K (g :: gs) :=
  { m with member := .tail g m.member }

inductive Verdict (K : KB) (gs : List Goal) where
  | yes (proof : Entails K gs)
  | no (model : Counterexample K gs)
  | unknown (why : String)

private def testGoal (K : KB) (fuel : Nat) (P : Prep K) (g : Goal) : KVerdict K (violation "" g) :=
  match g with
  | .sub c d =>
    match told? K c d with
    | some h => .unsat ((KB.sub_iff K c d).1 h.down)
    | none => isSatI K (violation "" (.sub c d)) fuel (P := P)
  | other => isSatI K (violation "" other) fuel (P := P)

/-- Keep checking after an unknown since one counterexample suffices. -/
def checkWith (K : KB) (fuel : Nat) (P : Prep K) (ha : "" ∉ K.nomsWith .top) :
    (gs : List Goal) → Verdict K gs
  | [] => .yes (by simp [Entails])
  | g :: gs =>
    match testGoal K fuel P g with
    | .sat m i _ =>
      if ok : Graph.check K m = true ∧ i < m.n ∧ m.holds K.rbox (violation "" g) i = true then
        .no ⟨m, i, g, .head _, ok.1, ok.2.1, ok.2.2⟩
      else .unknown "invalid counterexample"
    | .unsat h =>
      match checkWith K fuel P ha gs with
      | .yes ht => .yes (by
        intro I hi t ht'
        rcases List.mem_cons.mp ht' with rfl | hm
        · exact sound ha h I hi
        · exact ht I hi t hm)
      | .no m => .no (m.weaken g)
      | .unknown w => .unknown w
    | .unknown w =>
      match checkWith K fuel P ha gs with
      | .no m => .no (m.weaken g)
      | _ => .unknown w

def check (K : KB) (fuel : Nat := defaultFuel) (gs : List Goal) : Verdict K gs :=
  if ha : "" ∉ K.nomsWith .top then checkWith K fuel K.prep ha gs
  else match gs with
    | [] => .yes (by simp [Entails])
    | _ => .unknown "reserved witness name in KB"

end Entail
end Dali
