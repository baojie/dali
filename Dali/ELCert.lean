import Dali.EL

/-!
# Checked certificates for EL subsumptions (v0.57)

The EL saturation (`Dali/EL.lean`) is unproved. To use what it derives as answers, it writes a
certificate: a list of steps, each concluding a fact C ⊑ D from facts concluded before it or from an
axiom of the knowledge base. `ELCert.check` recomputes every conclusion and compares concepts; it
trusts nothing in the certificate. `ELCert.check_sound`: every fact of a checked certificate holds in
every model of the knowledge base. The rules are those of the EL calculus on concepts, with role
inclusions, chains of two roles and transitive roles.
-/

namespace Dali
open Concept

/-- One step of a certificate. Numbers refer to the facts concluded by earlier steps, and to the
inclusions (`EL.inclusions`), role inclusions, chains and transitive roles of the knowledge base. -/
inductive ELStep where
  /-- C ⊑ C -/
  | refl (c : Concept)
  /-- C ⊑ ⊤ -/
  | top (c : Concept)
  /-- the k-th inclusion of the knowledge base -/
  | ax (k : Nat)
  /-- C ⊑ D and D ⊑ E give C ⊑ E -/
  | trans (i j : Nat)
  /-- C ⊑ D and C ⊑ E give C ⊑ D ⊓ E -/
  | andI (i j : Nat)
  /-- C ⊑ D ⊓ E gives C ⊑ D -/
  | andL (i : Nat)
  /-- C ⊑ D ⊓ E gives C ⊑ E -/
  | andR (i : Nat)
  /-- C ⊑ ∃r.D and D ⊑ E give C ⊑ ∃r.E -/
  | exMono (i j : Nat)
  /-- C ⊑ ∃r.D and C ⊑ ∀r.E give C ⊑ ∃r.(D ⊓ E) -/
  | exAll (i j : Nat)
  /-- C ⊑ ∃r.D and the k-th role inclusion r ⊑ s give C ⊑ ∃s.D -/
  | exRole (i k : Nat)
  /-- C ⊑ ∃r.D, D ⊑ ∃s.E and the k-th chain r ∘ s ⊑ t give C ⊑ ∃t.E -/
  | exChain (i j k : Nat)
  /-- C ⊑ ∃t.D, D ⊑ ∃t.E and the k-th transitive role t give C ⊑ ∃t.E -/
  | exTrans (i j k : Nat)
  /-- C ⊑ ∃r.⊥ gives C ⊑ ⊥ -/
  | exBot (i : Nat)
  /-- C ⊑ ⊥ gives C ⊑ D -/
  | botE (i : Nat) (d : Concept)
  /-- C ⊑ D and C ⊑ ¬D give C ⊑ ⊥ (disjoint classes) -/
  | clash (i j : Nat)
  deriving Repr, Inhabited

namespace ELCert

/-- The conclusion of a step, given the facts before it; `none` if the step does not apply. `ax` is
`EL.inclusions K` as an array, built once by `check` (v0.58.2: a list index made the check quadratic). -/
def concl (K : KB) (ax : Array (Concept × Concept)) (fs : Array (Concept × Concept)) :
    ELStep → Option (Concept × Concept)
  | .refl c => some (c, c)
  | .top c => some (c, .top)
  | .ax k => ax[k]?
  | .trans i j => match fs[i]?, fs[j]? with
    | some (c, d), some (d', e) => if d = d' then some (c, e) else none
    | _, _ => none
  | .andI i j => match fs[i]?, fs[j]? with
    | some (c, d), some (c', e) => if c = c' then some (c, .and d e) else none
    | _, _ => none
  | .andL i => match fs[i]? with
    | some (c, .and d _) => some (c, d)
    | _ => none
  | .andR i => match fs[i]? with
    | some (c, .and _ e) => some (c, e)
    | _ => none
  | .exMono i j => match fs[i]?, fs[j]? with
    | some (c, .ex r d), some (d', e) => if d = d' then some (c, .ex r e) else none
    | _, _ => none
  | .exAll i j => match fs[i]?, fs[j]? with
    | some (c, .ex r d), some (a, .all s e) =>
      if c = a ∧ r = s then some (c, .ex r (.and d e)) else none
    | _, _ => none
  | .exRole i k => match fs[i]?, K.rbox.incl[k]? with
    | some (c, .ex r d), some (r', s) => if r = r' then some (c, .ex s d) else none
    | _, _ => none
  | .exChain i j k => match fs[i]?, fs[j]?, K.rbox.chains[k]? with
    | some (c, .ex r d), some (d', .ex s e), some ([r', s'], t) =>
      if d = d' ∧ r = r' ∧ s = s' then some (c, .ex t e) else none
    | _, _, _ => none
  | .exTrans i j k => match fs[i]?, fs[j]?, K.rbox.trans[k]? with
    | some (c, .ex r d), some (d', .ex s e), some t =>
      if d = d' ∧ r = t ∧ s = t then some (c, .ex t e) else none
    | _, _, _ => none
  | .exBot i => match fs[i]? with
    | some (c, .ex _ .bot) => some (c, .bot)
    | _ => none
  | .botE i d => match fs[i]? with
    | some (c, .bot) => some (c, d)
    | _ => none
  | .clash i j => match fs[i]?, fs[j]? with
    | some (c, d), some (c', .neg d') => if c = c' ∧ d = d' then some (c, .bot) else none
    | _, _ => none

/-- Check a certificate: the facts it concludes, or `none` if a step does not apply -/
def check (K : KB) (steps : Array ELStep) : Option (Array (Concept × Concept)) :=
  let ax := (EL.inclusions K).toArray
  steps.foldlM (fun fs s => (concl K ax fs s).map fs.push) #[]

/-- Every fact of the array holds in every model of K -/
def Good (K : KB) (fs : Array (Concept × Concept)) : Prop :=
  ∀ (i : Nat) (f : Concept × Concept), fs[i]? = some f → K.Sub f.1 f.2

theorem inclusions_sound {K : KB} {p : Concept × Concept} (hp : p ∈ EL.inclusions K) :
    K.Sub p.1 p.2 := by
  intro I hI x hx
  simp only [EL.inclusions, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with ⟨q, hq, rfl | rfl⟩ | hp
  · exact (hI.1 q hq x).1 hx
  · exact (hI.1 q hq x).2 hx
  · exact hI.2.1 p hp x hx

theorem concl_sound {K : KB} {ax fs : Array (Concept × Concept)}
    (hax : ∀ (k : Nat) p, ax[k]? = some p → p ∈ EL.inclusions K) (hfs : Good K fs) :
    ∀ (s : ELStep) {f : Concept × Concept}, concl K ax fs s = some f → K.Sub f.1 f.2 := by
  intro s f h
  cases s with
  | refl c =>
    simp only [concl, Option.some.injEq] at h; subst h
    intro I _ x hx; exact hx
  | top c =>
    simp only [concl, Option.some.injEq] at h; subst h
    intro I _ x _; exact True.intro
  | ax k =>
    simp only [concl] at h
    exact inclusions_sound (hax k _ h)
  | trans i j =>
    simp only [concl] at h
    split at h
    · rename_i c d d' e hi hj
      split at h
      · rename_i hd; subst hd
        simp only [Option.some.injEq] at h; subst h
        intro I hI x hx
        exact hfs j _ hj I hI x (hfs i _ hi I hI x hx)
      · simp at h
    · simp at h
  | andI i j =>
    simp only [concl] at h
    split at h
    · rename_i c d c' e hi hj
      split at h
      · rename_i hc; subst hc
        simp only [Option.some.injEq] at h; subst h
        intro I hI x hx
        exact ⟨hfs i _ hi I hI x hx, hfs j _ hj I hI x hx⟩
      · simp at h
    · simp at h
  | andL i =>
    simp only [concl] at h
    split at h
    · rename_i c d e hi
      simp only [Option.some.injEq] at h; subst h
      intro I hI x hx
      exact (hfs i _ hi I hI x hx).1
    · simp at h
  | andR i =>
    simp only [concl] at h
    split at h
    · rename_i c d e hi
      simp only [Option.some.injEq] at h; subst h
      intro I hI x hx
      exact (hfs i _ hi I hI x hx).2
    · simp at h
  | exMono i j =>
    simp only [concl] at h
    split at h
    · rename_i c r d d' e hi hj
      split at h
      · rename_i hd; subst hd
        simp only [Option.some.injEq] at h; subst h
        intro I hI x hx
        obtain ⟨y, hr, hy⟩ := hfs i _ hi I hI x hx
        exact ⟨y, hr, hfs j _ hj I hI y hy⟩
      · simp at h
    · simp at h
  | exAll i j =>
    simp only [concl] at h
    split at h
    · rename_i c r d a s e hi hj
      split at h
      · rename_i eq
        obtain ⟨rfl, rfl⟩ := eq
        simp only [Option.some.injEq] at h; subst h
        intro I hI x hx
        obtain ⟨y, hr, hy⟩ := hfs i _ hi I hI x hx
        exact ⟨y, hr, hy, hfs j _ hj I hI x hx y hr⟩
      · simp at h
    · simp at h
  | exRole i k =>
    simp only [concl] at h
    split at h
    · rename_i c r d r' s hi hk
      split at h
      · rename_i hr; subst hr
        simp only [Option.some.injEq] at h; subst h
        intro I hI x hx
        obtain ⟨y, hxy, hy⟩ := hfs i _ hi I hI x hx
        exact ⟨y, hI.2.2.1.1 _ (List.mem_of_getElem? hk) x y hxy, hy⟩
      · simp at h
    · simp at h
  | exChain i j k =>
    simp only [concl] at h
    split at h
    · rename_i c r d d' s e r' s' t hi hj hk
      split at h
      · rename_i hc
        obtain ⟨hd, hr, hs⟩ := hc
        subst hd; subst hr; subst hs
        simp only [Option.some.injEq] at h; subst h
        intro I hI x hx
        obtain ⟨y, hxy, hy⟩ := hfs i _ hi I hI x hx
        obtain ⟨z, hyz, hz⟩ := hfs j _ hj I hI y hy
        refine ⟨z, hI.2.2.1.2.2.2.1 _ (List.mem_of_getElem? hk) x z ?_, hz⟩
        exact ⟨y, hxy, z, hyz, rfl⟩
      · simp at h
    · simp at h
  | exTrans i j k =>
    simp only [concl] at h
    split at h
    · rename_i c r d d' s e t hi hj hk
      split at h
      · rename_i hc
        obtain ⟨hd, hr, hs⟩ := hc
        subst hd; subst hr; subst hs
        simp only [Option.some.injEq] at h; subst h
        intro I hI x hx
        obtain ⟨y, hxy, hy⟩ := hfs i _ hi I hI x hx
        obtain ⟨z, hyz, hz⟩ := hfs j _ hj I hI y hy
        exact ⟨z, hI.2.2.1.2.1 _ (List.mem_of_getElem? hk) x y z hxy hyz, hz⟩
      · simp at h
    · simp at h
  | exBot i =>
    simp only [concl] at h
    split at h
    · rename_i c r hi
      simp only [Option.some.injEq] at h; subst h
      intro I hI x hx
      obtain ⟨_, _, hy⟩ := hfs i _ hi I hI x hx
      exact hy.elim
    · simp at h
  | botE i d =>
    simp only [concl] at h
    split at h
    · rename_i c hi
      simp only [Option.some.injEq] at h; subst h
      intro I hI x hx
      exact (hfs i _ hi I hI x hx).elim
    · simp at h
  | clash i j =>
    simp only [concl] at h
    split at h
    · rename_i c d c' d' hi hj
      split at h
      · rename_i hc
        obtain ⟨hc, hd⟩ := hc
        subst hc; subst hd
        simp only [Option.some.injEq] at h; subst h
        intro I hI x hx
        exact (hfs j _ hj I hI x hx) (hfs i _ hi I hI x hx)
      · simp at h
    · simp at h

theorem good_push {K : KB} {fs : Array (Concept × Concept)} {f : Concept × Concept}
    (hfs : Good K fs) (hf : K.Sub f.1 f.2) : Good K (fs.push f) := by
  intro i g hg
  rw [Array.getElem?_push] at hg
  split at hg
  · simp only [Option.some.injEq] at hg; subst hg; exact hf
  · exact hfs i g hg

theorem good_foldl {K : KB} {ax : Array (Concept × Concept)}
    (hax : ∀ (k : Nat) p, ax[k]? = some p → p ∈ EL.inclusions K) (l : List ELStep) :
    ∀ (fs out : Array (Concept × Concept)), Good K fs →
      l.foldlM (fun fs s => (concl K ax fs s).map fs.push) fs = some out → Good K out := by
  induction l with
  | nil => intro fs out hfs h; simp only [List.foldlM, pure, Option.some.injEq] at h; subst h; exact hfs
  | cons s l ih =>
    intro fs out hfs h
    simp only [List.foldlM] at h
    cases hc : concl K ax fs s with
    | none => simp [hc] at h
    | some f =>
      simp only [hc, Option.map_some, bind, Option.bind_some] at h
      exact ih _ _ (good_push hfs (concl_sound hax hfs s hc)) h

/-- Every fact of a checked certificate holds in every model of K -/
theorem check_sound {K : KB} {steps : Array ELStep} {out : Array (Concept × Concept)}
    (h : check K steps = some out) : Good K out := by
  unfold check at h
  rw [← Array.foldlM_toList] at h
  exact good_foldl (fun k p hk => List.mem_of_getElem? (by simpa using hk)) steps.toList #[] out
    (fun i f hf => by simp at hf) h

end ELCert

end Dali
