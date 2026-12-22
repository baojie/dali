import Dali.Semantics

/-!
# Tableau reasoner: deciding concept satisfiability, with a proof attached to every answer

The classic ALC tableau (without a TBox): at a node, decompose the ⊓s in the label and try the
branches of each ⊔ in turn, until only literals and ∃/∀ remain. If there is a clash (⊥, or both A
and ¬A), the branch closes; otherwise, create an r-successor for each ∃r.C, labeled with C plus
every D from some ∀r.D, and recurse.

The two directions are guaranteed in different ways:

- **Unsatisfiable**: proved by `tab_sound`: whenever `tab` reports closure, no element of any
  interpretation satisfies the input.
- **Satisfiable**: `tab` builds a finite tree model along the way. Rather than proving the
  construction correct, we evaluate the original concept on the model with `holds`, and
  `holds_iff` proves that a result of true really means it is a model. This is certificate
  checking: the reasoner may have bugs, but a wrong answer cannot pass the check.

`isSat` combines the two; its return type `Verdict c` itself carries the proof. Termination is not
proved; fuel serves as a safeguard instead, and when it runs out the reasoner honestly returns
`unknown`.
-/

namespace Dali
open Concept

/-! ## Tree models and model checking -/

/-- A finite tree model: each node records the atomic concepts it belongs to, each edge a role name -/
inductive Model where
  | node (atoms : List String) (succ : List (Role × Model))
  deriving Repr, Inhabited

namespace Model

def atoms : Model → List String | node a _ => a
def succ : Model → List (Role × Model) | node _ s => s

/-- The interpretation induced by tree models: the domain is the set of all trees, and r connects a node to each r-subtree it lists -/
def interp : Interp where
  Δ := Model
  conc a m := a ∈ m.atoms
  role r m m' := (r, m') ∈ m.succ
  nm _ m := m = default
  val _ := none

/-- Evaluate the truth value of a concept at a node of the model -/
def holds (m : Model) : Concept → Bool
  | .top => true
  | .bot => false
  | .atom a => m.atoms.contains a
  | .neg c => !m.holds c
  | .and c d => m.holds c && m.holds d
  | .or c d => m.holds c || m.holds d
  | .ex r c => m.succ.any fun p => p.1 == r && p.2.holds c
  | .all r c => m.succ.all fun p => p.1 != r || p.2.holds c
  | .atLeast .. | .atMost .. | .nom _ | .self _ | .data _ => false

/-- Model checking is correct: the computed truth value is the truth value under Tarskian semantics (since v0.4, only for concepts without number restrictions) -/
theorem holds_iff (c : Concept) (hq : c.qfree = true) : ∀ m : Model, m.holds c = true ↔ c.sem interp m := by
  induction c with
  | top => intro m; simp [holds, sem]
  | bot => intro m; simp [holds, sem]
  | atom a => intro m; simp [holds, sem, interp]
  | neg c ih => intro m; simp [qfree] at hq; simp [holds, sem, ← ih hq]
  | and c d ihc ihd =>
    intro m; simp [qfree] at hq; simp [holds, sem, ihc hq.1, ihd hq.2]
  | or c d ihc ihd =>
    intro m; simp [qfree] at hq; simp [holds, sem, ihc hq.1, ihd hq.2]
  | atLeast => simp [qfree] at hq
  | atMost => simp [qfree] at hq
  | nom => simp [qfree] at hq
  | self => simp [qfree] at hq
  | data => simp [qfree] at hq
  | ex r c ih =>
    intro m
    simp only [qfree] at hq
    simp only [holds, sem, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, ih hq]
    constructor
    · rintro ⟨⟨r', y⟩, hmem, rfl, hy⟩; exact ⟨y, hmem, hy⟩
    · rintro ⟨y, hmem, hy⟩; exact ⟨(r, y), hmem, rfl, hy⟩
  | all r c ih =>
    intro m
    simp only [qfree] at hq
    simp only [holds, sem, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, ih hq]
    constructor
    · intro h y hy
      rcases h (r, y) hy with h | h
      · exact absurd rfl h
      · exact h
    · rintro h ⟨r', y⟩ hmem
      by_cases hr : r' = r
      · subst hr; exact .inr (h y hmem)
      · exact .inl hr

/-- Indented printing, one node per line; `label` determines what is printed at each node (atomic concepts by default) -/
partial def render (m : Model) (label : Model → List String := atoms)
    (indent : String := "") (name : String := "x") : List String :=
  let ls := label m
  let atomsStr := if ls.isEmpty then "(nothing)" else ", ".intercalate ls
  (indent ++ name ++ " : " ++ atomsStr) ::
    ((m.succ.zip (List.range m.succ.length)).flatMap fun ((r, k), i) =>
      render k label (indent ++ "  ") (s!"—{r}→ " ++ name ++ s!"{i+1}"))

end Model

/-! ## tableau -/

inductive Result where
  | unsat
  | sat (m : Model)
  | unknown
  deriving Repr, Inhabited

/-- The ∃r.C in a label -/
def exsOf (l : List Concept) : List (Role × Concept) :=
  l.filterMap fun | .ex r c => some (r, c) | _ => none

/-- The D of every ∀r.D in a label -/
def allsOf (r : Role) (l : List Concept) : List Concept :=
  l.filterMap fun | .all r' d => if r' = r then some d else none | _ => none

def posAtoms (l : List Concept) : List String :=
  (l.filterMap fun | .atom a => some a | _ => none).eraseDups

/-- A clash: ⊥, or both A and ¬A -/
def clash (l : List Concept) : Bool :=
  l.contains .bot || l.any fun | .atom a => l.contains (.neg (.atom a)) | _ => false

/-- If all successors are open, assemble them into a model -/
def collect : List (Role × Result) → Option (List (Role × Model))
  | [] => some []
  | (r, .sat m) :: rest => (collect rest).map ((r, m) :: ·)
  | _ :: _ => none

def isUnsat : Result → Bool | .unsat => true | _ => false

def combine (done : List Concept) (ch : List (Role × Result)) : Result :=
  if ch.any (fun p => isUnsat p.2) then .unsat
  else match collect ch with
    | some kids => .sat (.node (posAtoms done) kids)
    | none => .unknown

/-- `tab n todo done`: `todo` holds the concepts not yet processed, `done` those already processed (only literals and ∃/∀); `n` is the fuel -/
def tab : Nat → List Concept → List Concept → Result
  | 0, _, _ => .unknown
  | n+1, .and c d :: todo, done => tab n (c :: d :: todo) done
  | n+1, .or c d :: todo, done =>
    match tab n (c :: todo) done with
    | .unsat => tab n (d :: todo) done
    | r => r
  | n+1, c :: todo, done => tab n todo (c :: done)
  | n+1, [], done =>
    if clash done then .unsat
    else combine done ((exsOf done).map fun (r, c) => (r, tab n (c :: allsOf r done) []))

/-! ## Soundness: if tab says unsatisfiable, it really is unsatisfiable -/

/-- A list of concepts is jointly satisfiable -/
def SatL (l : List Concept) : Prop := ∃ (I : Interp) (x : I.Δ), ∀ c ∈ l, c.sem I x

theorem mem_exsOf {l : List Concept} {r c} (h : (r, c) ∈ exsOf l) : Concept.ex r c ∈ l := by
  simp only [exsOf, List.mem_filterMap] at h
  obtain ⟨a, ha, he⟩ := h
  cases a <;> simp at he
  obtain ⟨rfl, rfl⟩ := he; exact ha

theorem mem_allsOf {l : List Concept} {r d} (h : d ∈ allsOf r l) : Concept.all r d ∈ l := by
  simp only [allsOf, List.mem_filterMap] at h
  obtain ⟨a, ha, he⟩ := h
  cases a <;> simp at he
  obtain ⟨rfl, rfl⟩ := he; exact ha

theorem clash_sound {l : List Concept} (h : clash l = true) : ¬ SatL l := by
  rintro ⟨I, x, hx⟩
  simp only [clash, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
  rcases h with h | ⟨a, ha, h⟩
  · exact hx _ h
  · cases a <;> simp at h
    exact hx _ h (hx _ ha)

theorem combine_unsat {done : List Concept} {ch : List (Role × Result)}
    (h : combine done ch = .unsat) : ∃ p ∈ ch, p.2 = .unsat := by
  unfold combine at h
  split at h
  · rename_i hany
    simp only [List.any_eq_true] at hany
    obtain ⟨p, hp, hu⟩ := hany
    refine ⟨p, hp, ?_⟩
    cases h' : p.2 <;> simp_all [isUnsat]
  · split at h <;> simp at h

theorem tab_sound : ∀ (n : Nat) (todo done : List Concept),
    tab n todo done = .unsat → ¬ SatL (todo ++ done) := by
  intro n
  induction n with
  | zero => intro todo done h; simp [tab] at h
  | succ n ih =>
    intro todo done h hsat
    obtain ⟨I, x, hx⟩ := hsat
    -- other concepts are moved to done: satisfiability is unchanged
    have move : ∀ c todo', tab n todo' (c :: done) = .unsat → (∀ e ∈ c :: todo' ++ done, e.sem I x) → False :=
      fun c todo' h hx => ih _ _ h ⟨I, x, fun e he => hx e (by
        simp only [List.mem_append, List.mem_cons, List.cons_append] at he ⊢; grind)⟩
    cases todo with
    | nil =>
      -- node fully processed: a clash, or some ∃-successor closes
      simp only [tab] at h
      split at h
      · rename_i hcl; exact clash_sound hcl ⟨I, x, by simpa using hx⟩
      · obtain ⟨p, hp, hu⟩ := combine_unsat h
        simp only [List.mem_map] at hp
        obtain ⟨⟨r, c⟩, hrc, rfl⟩ := hp
        have hex := hx (.ex r c) (by simpa using mem_exsOf hrc)
        obtain ⟨y, hry, hy⟩ := hex
        apply ih _ _ hu
        refine ⟨I, y, fun e he => ?_⟩
        simp only [List.append_nil, List.mem_cons] at he
        rcases he with rfl | he
        · exact hy
        · exact hx (.all r e) (by simpa using mem_allsOf he) y hry
    | cons c todo' =>
      cases c with
      | and c d =>
        -- ⊓: decompose
        simp only [tab] at h
        apply ih _ _ h
        refine ⟨I, x, fun e he => ?_⟩
        have hcd := hx (.and c d) (by simp)
        simp only [List.cons_append, List.mem_cons] at he
        rcases he with rfl | rfl | he
        · exact hcd.1
        · exact hcd.2
        · exact hx e (by simp [he])
      | or c d =>
        -- ⊔: both branches close
        simp only [tab] at h
        have hcd := hx (.or c d) (by simp)
        have hrest : ∀ e ∈ todo' ++ done, e.sem I x := fun e he => hx e (by simp [he])
        split at h
        · rename_i hl
          rcases hcd with hc | hd
          · exact ih _ _ hl ⟨I, x, fun e he => by
              simp only [List.cons_append, List.mem_cons] at he
              rcases he with rfl | he
              · exact hc
              · exact hrest e he⟩
          · exact ih _ _ h ⟨I, x, fun e he => by
              simp only [List.cons_append, List.mem_cons] at he
              rcases he with rfl | he
              · exact hd
              · exact hrest e he⟩
        · rename_i hl; exact hl h
      | top => simp only [tab] at h; exact move _ _ h hx
      | bot => simp only [tab] at h; exact move _ _ h hx
      | atom a => simp only [tab] at h; exact move _ _ h hx
      | neg c => simp only [tab] at h; exact move _ _ h hx
      | ex r c => simp only [tab] at h; exact move _ _ h hx
      | all r c => simp only [tab] at h; exact move _ _ h hx
      | atLeast n r c => simp only [tab] at h; exact move _ _ h hx
      | atMost n r c => simp only [tab] at h; exact move _ _ h hx
      | nom a => simp only [tab] at h; exact move _ _ h hx
      | self r => simp only [tab] at h; exact move _ _ h hx
      | data a => simp only [tab] at h; exact move _ _ h hx

/-! ## Public interface: answers are returned together with proofs -/

/-- Fuel: the number of steps at each node is bounded by the total label size, which strictly decreases along the tree, so the square suffices -/
def fuel (c : Concept) : Nat := (c.size + 2) ^ 2

inductive Verdict (c : Concept) where
  | sat (m : Model) (h : Satisfiable c)
  | unsat (h : ¬ Satisfiable c)
  | unknown (why : String)

def isSat (c : Concept) : Verdict c :=
  let c' := nnf c
  match h : tab (fuel c') [c'] [] with
  | .unsat => .unsat fun ⟨I, x, hc⟩ =>
      tab_sound _ _ _ h ⟨I, x, by simpa using (nnf_sem I c x).2 hc⟩
  | .sat m =>
    if hq : c.qfree = true then
      if hm : m.holds c then .sat m ⟨Model.interp, m, (Model.holds_iff c hq m).1 hm⟩
      else .unknown "the model produced by the reasoner failed the check (reasoner bug)"
    else .unknown "the v0.1 reasoner does not support number restrictions or nominals"
  | .unknown => .unknown "out of fuel"

inductive SubVerdict (c d : Concept) where
  | yes (h : Subsumes c d)
  /-- Counterexample: the root of the model belongs to c but not to d -/
  | no (m : Model) (h : ¬ Subsumes c d)
  | unknown (why : String)

def isSub (c d : Concept) : SubVerdict c d :=
  match isSat (c ⊓ ∼d) with
  | .unsat h => .yes ((subsumes_iff c d).2 h)
  | .sat m h => .no m fun hs => (subsumes_iff c d).1 hs h
  | .unknown why => .unknown why

def SubVerdict.isYes {c d} : SubVerdict c d → Bool | .yes _ => true | _ => false

theorem SubVerdict.sound {c d : Concept} (v : SubVerdict c d) (h : v.isYes = true) : Subsumes c d := by
  cases v with
  | yes h' => exact h'
  | _ => simp [isYes] at h

end Dali
