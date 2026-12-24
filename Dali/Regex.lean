/-!
# Regular expressions over code points (v0.26)

The data atom `pat` says that a text, or its language tag, matches one of these expressions. The
readers translate XSD patterns, length facets, the lexical spaces of the string datatypes and
language ranges into them (`scripts/xsdregex.py`, which also expands the Unicode classes), and
send them in a small prefix notation that `Re.parse` reads.

Matching uses Brzozowski derivatives and is structurally recursive. What a pattern means is defined
by `Re.accepts`. `Re.isEmpty` shows that an expression matches nothing, with a proof: it looks for a
list of expressions that is closed under derivatives (`closed_sound`). `refute` uses it on the
patterns of a set of literals. `Re.samples` finds strings for models; it is unproved, and the model
checker tests what it returns.
-/

namespace Dali

inductive Re where
  /-- No string -/
  | none
  /-- The empty string -/
  | eps
  /-- One character, in one of the ranges of code points -/
  | cls (rs : List (Nat × Nat))
  | seq (a b : Re)
  | alt (a b : Re)
  /-- Strings that match both -/
  | both (a b : Re)
  /-- lo to hi repetitions, or at least lo -/
  | rep (a : Re) (lo : Nat) (hi : Option Nat)
  /-- Strings that do not match; only `refute` builds these -/
  | not (a : Re)
  deriving DecidableEq, Repr, Inhabited

namespace Re

def nullable : Re → Bool
  | .none => false
  | .eps => true
  | .cls _ => false
  | .seq a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | .both a b => a.nullable && b.nullable
  | .rep a lo _ => lo == 0 || a.nullable
  | .not a => !a.nullable

def mkSeq : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | .eps, b => b
  | a, .eps => a
  | a, b => .seq a b

def mkAlt : Re → Re → Re
  | .none, b => b
  | a, .none => a
  | a, b => if a == b then a else .alt a b

def mkBoth : Re → Re → Re
  | .none, _ => .none
  | _, .none => .none
  | a, b => if a == b then a else .both a b

def inRanges (rs : List (Nat × Nat)) (c : Nat) : Bool := rs.any fun p => p.1 ≤ c && c ≤ p.2

/-- The strings w such that c w accepts -/
def deriv (c : Nat) : Re → Re
  | .none => .none
  | .eps => .none
  | .cls rs => if inRanges rs c then .eps else .none
  | .seq a b =>
    let d := mkSeq (deriv c a) b
    if a.nullable then mkAlt d (deriv c b) else d
  | .alt a b => mkAlt (deriv c a) (deriv c b)
  | .both a b => mkBoth (deriv c a) (deriv c b)
  | .rep a lo hi =>
    if hi == some 0 then .none else mkSeq (deriv c a) (.rep a (lo - 1) (hi.map (· - 1)))
  | .not a => .not (deriv c a)

def run (r : Re) (w : List Char) : Re := w.foldl (fun r ch => deriv ch.toNat r) r

def accepts (r : Re) (s : String) : Bool := (run r s.toList).nullable

/-! ## Emptiness, with proof

A list of expressions that contains r, has no nullable member and contains the derivatives of its
members by every character shows that r matches nothing. The derivative of q depends on the
character only through the ranges in q, so it suffices to try one character for each way of being in
or out of the ranges: the largest of 0, the lower ends and the upper ends plus one that is at most
the character. -/

def ranges : Re → List (Nat × Nat)
  | .cls rs => rs
  | .seq a b | .alt a b | .both a b => ranges a ++ ranges b
  | .rep a _ _ | .not a => ranges a
  | _ => []

def reps (rs : List (Nat × Nat)) : List Nat := 0 :: rs.flatMap fun p => [p.1, p.2 + 1]

def closed (S : List Re) : Bool :=
  let cs := reps (S.flatMap ranges)
  S.all fun q => !q.nullable && cs.all fun c => S.contains (deriv c q)

theorem deriv_mkBoth (c : Nat) (a b : Re) : deriv c (mkBoth a b) = mkBoth (deriv c a) (deriv c b) := by
  unfold mkBoth
  split
  · simp [deriv]
  · cases hd : deriv c a <;> simp_all [deriv]
  · split
    · rename_i h; simp only [beq_iff_eq] at h; subst h
      cases hd : deriv c a <;> simp
    · rfl

theorem nullable_mkBoth (a b : Re) : (mkBoth a b).nullable = (a.nullable && b.nullable) := by
  unfold mkBoth
  split
  · simp [nullable]
  · simp [nullable]
  · split
    · rename_i h; simp only [beq_iff_eq] at h; subst h; simp
    · simp [nullable]

theorem run_cons (r : Re) (ch : Char) (w : List Char) : run r (ch :: w) = run (deriv ch.toNat r) w := rfl

theorem run_mkBoth (a b : Re) (w : List Char) :
    (run (mkBoth a b) w).nullable = ((run a w).nullable && (run b w).nullable) := by
  induction w generalizing a b with
  | nil => exact nullable_mkBoth a b
  | cons ch w ih => rw [run_cons, run_cons, run_cons, deriv_mkBoth]; exact ih _ _

theorem run_both (a b : Re) (w : List Char) :
    (run (.both a b) w).nullable = ((run a w).nullable && (run b w).nullable) := by
  cases w with
  | nil => rfl
  | cons ch w => rw [run_cons, run_cons, run_cons]; exact run_mkBoth _ _ w

theorem run_not (a : Re) (w : List Char) : (run (.not a) w).nullable = !(run a w).nullable := by
  induction w generalizing a with
  | nil => rfl
  | cons ch w ih => rw [run_cons, run_cons]; exact ih _

theorem run_none (w : List Char) : (run .none w).nullable = false := by
  induction w with
  | nil => rfl
  | cons ch w ih => rw [run_cons]; exact ih

theorem inRanges_congr {rs : List (Nat × Nat)} {c c' : Nat}
    (h : ∀ p ∈ rs, (p.1 ≤ c ∧ c ≤ p.2) ↔ (p.1 ≤ c' ∧ c' ≤ p.2)) : inRanges rs c = inRanges rs c' := by
  unfold inRanges
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨p, hp, h1⟩ => ⟨p, hp, (h p hp).1 h1⟩, fun ⟨p, hp, h1⟩ => ⟨p, hp, (h p hp).2 h1⟩⟩

theorem deriv_congr {c c' : Nat} : ∀ (q : Re),
    (∀ p ∈ ranges q, (p.1 ≤ c ∧ c ≤ p.2) ↔ (p.1 ≤ c' ∧ c' ≤ p.2)) → deriv c q = deriv c' q
  | .none, _ | .eps, _ => rfl
  | .cls rs, h => by simp only [deriv, inRanges_congr (rs := rs) h]
  | .seq a b, h | .alt a b, h | .both a b, h => by
    have ha := deriv_congr a fun p hp => h p (List.mem_append_left _ hp)
    have hb := deriv_congr b fun p hp => h p (List.mem_append_right _ hp)
    simp only [deriv, ha, hb]
  | .rep a lo hi, h => by simp only [deriv, deriv_congr a h]
  | .not a, h => by simp only [deriv, deriv_congr a h]

/-- The largest element of the list that is at most c, or 0 -/
def maxBelow (c : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x ≤ c ∧ maxBelow c xs < x then x else maxBelow c xs

theorem maxBelow_le (c : Nat) : ∀ l, maxBelow c l ≤ c
  | [] => Nat.zero_le _
  | x :: xs => by
    have := maxBelow_le c xs
    simp only [maxBelow]; split <;> omega

theorem le_maxBelow (c : Nat) : ∀ l, ∀ x ∈ l, x ≤ c → x ≤ maxBelow c l
  | [], _, h, _ => nomatch h
  | y :: ys, x, hx, hc => by
    simp only [maxBelow]
    rcases List.mem_cons.1 hx with rfl | hx
    · split <;> omega
    · have := le_maxBelow c ys x hx hc
      split <;> omega

theorem maxBelow_mem (c : Nat) : ∀ l, maxBelow c l = 0 ∨ maxBelow c l ∈ l
  | [] => .inl rfl
  | x :: xs => by
    simp only [maxBelow]
    split
    · exact .inr List.mem_cons_self
    · rcases maxBelow_mem c xs with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

theorem rep_exists (R : List (Nat × Nat)) (c : Nat) :
    ∃ c' ∈ reps R, ∀ p ∈ R, (p.1 ≤ c ∧ c ≤ p.2) ↔ (p.1 ≤ c' ∧ c' ≤ p.2) := by
  refine ⟨maxBelow c (reps R), ?_, ?_⟩
  · rcases maxBelow_mem c (reps R) with h | h
    · rw [h]; exact List.mem_cons_self
    · exact h
  · intro p hp
    have hlo : p.1 ∈ reps R := List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)
    have hhi : p.2 + 1 ∈ reps R := List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)
    have h1 := maxBelow_le c (reps R)
    have h2 := le_maxBelow c (reps R) _ hlo
    have h3 := le_maxBelow c (reps R) _ hhi
    constructor
    · intro ⟨a, b⟩; have := h2 a; omega
    · intro ⟨a, b⟩
      refine ⟨by omega, ?_⟩
      by_cases hc : p.2 + 1 ≤ c
      · have := h3 hc; omega
      · omega

theorem closed_sound {S : List Re} (h : closed S = true) :
    ∀ q ∈ S, ∀ w, (run q w).nullable = false := by
  simp only [closed, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
  intro q hq w
  induction w generalizing q with
  | nil => exact (h q hq).1
  | cons ch w ih =>
    rw [run_cons]
    obtain ⟨c', hc', he⟩ := rep_exists (S.flatMap ranges) ch.toNat
    rw [deriv_congr q fun p hp => he p (List.mem_flatMap.2 ⟨q, hq, hp⟩)]
    exact ih _ ((h q hq).2 c' hc')

/-- Exactly the string cs -/
def word : List Char → Re
  | [] => .eps
  | c :: cs => .seq (.cls [(c.toNat, c.toNat)]) (word cs)

theorem mkSeq_eps (b : Re) : mkSeq .eps b = b := by
  cases b <;> rfl

theorem word_run : ∀ (cs w : List Char), (run (word cs) w).nullable = true → w = cs
  | [], [], _ => rfl
  | [], d :: w, h => by
    rw [run_cons] at h
    simp only [word, deriv] at h
    rw [run_none] at h; cases h
  | c :: cs, [], h => by simp [run, word, nullable] at h
  | c :: cs, d :: w, h => by
    rw [run_cons] at h
    simp only [word, deriv, nullable, ite_false, Bool.false_eq_true, inRanges,
      List.any_cons, List.any_nil, Bool.or_false] at h
    by_cases hd : c.toNat ≤ d.toNat ∧ d.toNat ≤ c.toNat
    · have he : d = c := Char.toNat_inj.1 (by omega)
      subst he
      simp only [Nat.le_refl, decide_true, Bool.and_self, ite_true, mkSeq_eps] at h
      rw [word_run cs w h]
    · have : (decide (c.toNat ≤ d.toNat) && decide (d.toNat ≤ c.toNat)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [this] at h
      simp only [Bool.false_eq_true, ite_false, mkSeq] at h
      rw [run_none] at h; cases h

/-- Breadth-first search for a closed list (unproved; `closed` checks the result) -/
def explore (cs : List Nat) : Nat → List Re → List Re → Option (List Re)
  | 0, _, _ => Option.none
  | _ + 1, [], seen => some seen
  | fuel + 1, q :: todo, seen =>
    if q.nullable then Option.none else
    let seen := q :: seen
    let new := (cs.map (deriv · q)).foldl (fun acc d =>
      if seen.contains d || todo.contains d || acc.contains d then acc else acc ++ [d]) []
    explore cs fuel (todo ++ new) seen

/-- r matches no string. Each class adds to the characters tried, so large Unicode classes cost more -/
def isEmpty (r : Re) (fuel : Nat := 400) : Bool :=
  match explore (reps (ranges r)).eraseDups fuel [r] [] with
  | some S => S.contains r && closed S
  | Option.none => false

theorem isEmpty_sound {r : Re} {fuel} (h : isEmpty r fuel = true) (s : String) : r.accepts s = false := by
  unfold isEmpty at h
  split at h
  · simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact closed_sound h.2 r h.1 s.toList
  · simp at h

/-! ## The prefix notation

`0` no string, `1` the empty string, `c n l₁ h₁ … lₙ hₙ` a class, `s A B`, `a A B`, `i A B`,
`r lo hi A` with `-` for no upper bound, `n A`. Tokens are separated by spaces. -/

def parseAux : Nat → List String → Option (Re × List String)
  | 0, _ => Option.none
  | _ + 1, [] => Option.none
  | fuel + 1, t :: ts =>
    match t with
    | "0" => some (.none, ts)
    | "1" => some (.eps, ts)
    | "c" => do
      let n ← ts.head?.bind String.toNat?
      let rest := ts.tail
      let nums ← (rest.take (2 * n)).mapM String.toNat?
      if nums.length != 2 * n then Option.none
      let pairs := (List.range n).map fun i => (nums.getD (2 * i) 0, nums.getD (2 * i + 1) 0)
      some (.cls pairs, rest.drop (2 * n))
    | "n" => do
      let (a, ts) ← parseAux fuel ts
      some (.not a, ts)
    | "s" | "a" | "i" => do
      let (a, ts) ← parseAux fuel ts
      let (b, ts) ← parseAux fuel ts
      some (match t with | "s" => .seq a b | "a" => .alt a b | _ => .both a b, ts)
    | "r" => do
      match ts with
      | lo :: hi :: ts =>
        let lo ← lo.toNat?
        let hi ← if hi == "-" then some Option.none else (hi.toNat?).map some
        let (a, ts) ← parseAux fuel ts
        some (.rep a lo hi, ts)
      | _ => Option.none
    | _ => Option.none

/-- The prefix notation of r, which `parse` reads back -/
def encode : Re → String
  | .none => "0"
  | .eps => "1"
  | .cls rs => s!"c {rs.length}" ++ String.join (rs.map fun p => s!" {p.1} {p.2}")
  | .seq a b => "s " ++ encode a ++ " " ++ encode b
  | .alt a b => "a " ++ encode a ++ " " ++ encode b
  | .both a b => "i " ++ encode a ++ " " ++ encode b
  | .rep a lo hi => s!"r {lo} " ++ (match hi with | some h => toString h | Option.none => "-") ++ " " ++ encode a
  | .not a => "n " ++ encode a

def parse (src : String) : Option Re :=
  let ts := (src.splitOn " ").filter (· ≠ "")
  match parseAux (ts.length + 1) ts with
  | some (r, []) => some r
  | _ => Option.none

/-- The expression a source stands for; one that does not parse matches nothing -/
def ofSrc (src : String) : Re := (parse src).getD .none

/-! ## Strings for models (unproved) -/

/-- The characters worth trying: the ends of the ranges, and a few ordinary ones -/
def alphabet : Re → List Nat
  | .cls rs => rs.flatMap fun p => [p.1, p.2] ++ (if p.1 ≤ 97 && 97 ≤ p.2 then [97, 98] else [])
  | .seq a b | .alt a b | .both a b => alphabet a ++ alphabet b
  | .rep a _ _ | .not a => alphabet a
  | _ => []

/-- Up to n strings that match, shortest first, found by a breadth-first walk over derivatives -/
def samples (r : Re) (n : Nat) (depth : Nat := 48) (width : Nat := 400) : List String :=
  let chars := ((alphabet r).eraseDups.filter (· < 0x110000)).take 64
  let rec walk : Nat → List (List Char × Re) → List String → List String
    | 0, _, found => found
    | _ + 1, [], found => found
    | fuel + 1, layer, found =>
      let found := found ++ (layer.filter (·.2.nullable)).map (fun p => String.ofList p.1.reverse)
      if found.length ≥ n then found.take n else
      let next := layer.flatMap fun (w, q) => chars.filterMap fun c =>
        let d := deriv c q
        if d == .none then Option.none else some (Char.ofNat c :: w, d)
      walk fuel (next.take width) found
  (walk (depth + 1) [([], r)] []).eraseDups.take n

end Re

end Dali

