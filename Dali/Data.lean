/-!
# Data values and data ranges (v0.15)

A data value is a rational number, an element of a discretely ordered sort (booleans, floating-point
numbers), or a text with an optional language tag. A data range is a Boolean combination of the
atoms in `DAtom`; the combinations are ordinary concepts, so only the atoms are defined here.
Every OWL datatype the readers accept is translated into these atoms.

`refute` recognizes contradictory sets of literals. It is the only part the tableau trusts, and
`refute_sound` proves that no value satisfies a set it rejects. It is deliberately incomplete: it
does not reject every contradictory set, which can only lead to the answer "unknown".
-/

namespace Dali

/-- A time zone, in minutes from UTC. (With `Option Int`, the generic comparison of options would
make the comparison of concepts, the hottest function of the engine, a third slower.) -/
inductive Zone where
  | none
  | offset (minutes : Int)
  deriving DecidableEq, Repr, Inhabited

inductive Value where
  /-- An element of owl:rational -/
  | num (q : Rat)
  /-- Element k of the discretely ordered sort s: "boolean", "float", "double", … -/
  | disc (s : String) (k : Int)
  | text (s lang : String)
  /-- A date and time: seconds on the time line, and the time zone in minutes if there is one.
  The same instant in two zones is two values, as in OWL (v0.17) -/
  | time (q : Rat) (zone : Zone)
  deriving DecidableEq, Repr, Inhabited

inductive DAtom where
  | any
  | num
  | dec
  | int
  /-- Numbers ≤ q, or < q if strict -/
  | le (strict : Bool) (q : Rat)
  | ge (strict : Bool) (q : Rat)
  | sort (s : String)
  | dle (s : String) (k : Int)
  | dge (s : String) (k : Int)
  | text
  /-- Texts without a language tag: xsd:string -/
  | plain
  | value (v : Value)
  /-- Dates with times; a time zone is at most 14 hours -/
  | time
  | zoned
  /-- Instants ≤ q, or < q if strict -/
  | tle (strict : Bool) (q : Rat)
  | tge (strict : Bool) (q : Rat)
  deriving DecidableEq, Repr, Inhabited

namespace DAtom

/-- q has a finite decimal expansion: its denominator divides a power of ten -/
def isDec (q : Rat) : Bool := 10 ^ (q.den.log2 + 1) % q.den == 0

def mem : DAtom → Value → Bool
  | .any, _ => true
  | .num, .num _ => true
  | .dec, .num q => isDec q
  | .int, .num q => q.den == 1
  | .le s b, .num q => decide (q ≤ b) && !(s && q == b)
  | .ge s b, .num q => decide (b ≤ q) && !(s && q == b)
  | .sort s, .disc t _ => s == t
  | .dle s b, .disc t k => s == t && decide (k ≤ b)
  | .dge s b, .disc t k => s == t && decide (b ≤ k)
  | .text, .text _ _ => true
  | .plain, .text _ l => l == ""
  | .value v, w => v == w
  | .time, .time _ .none => true
  | .time, .time _ (.offset m) => decide (-840 ≤ m) && decide (m ≤ 840)
  | .zoned, .time _ (.offset _) => true
  | .tle s b, .time q _ => decide (q ≤ b) && !(s && q == b)
  | .tge s b, .time q _ => decide (b ≤ q) && !(s && q == b)
  | _, _ => false

def toStr : DAtom → String
  | .any => "Literal" | .num => "rational" | .dec => "decimal" | .int => "integer"
  | .le s q => (if s then "< " else "≤ ") ++ toString q
  | .ge s q => (if s then "> " else "≥ ") ++ toString q
  | .sort s => s
  | .dle s k => s!"{s} ≤ {k}"
  | .dge s k => s!"{s} ≥ {k}"
  | .text => "text" | .plain => "string"
  | .time => "dateTime" | .zoned => "with time zone"
  | .tle s q => (if s then "before " else "until ") ++ toString q
  | .tge s q => (if s then "after " else "from ") ++ toString q
  | .value (.num q) => toString q
  | .value (.time q z) => s!"time {q}" ++ (match z with | .none => "" | .offset m => s!" zone {m}")
  | .value (.disc s k) => s!"{s}#{k}"
  | .value (.text s l) => s.quote ++ (if l == "" then "" else "@" ++ l)

end DAtom

/-- (true, a) says that a holds; (false, a) says that it does not -/
abbrev DLit := Bool × DAtom

def holdsAll (ls : List DLit) (v : Value) : Bool := ls.all fun l => l.2.mem v == l.1

theorem holdsAll_mem {ls : List DLit} {v : Value} (h : holdsAll ls v = true) {b a}
    (hl : (b, a) ∈ ls) : a.mem v = b := by
  simpa using List.all_eq_true.1 h _ hl

namespace Refute

/-- The truth value of an atom if it is the same for all numbers -/
def onNum : DAtom → Option Bool
  | .any | .num => some true
  | .dec | .int | .le .. | .ge .. | .value (.num _) => none
  | _ => some false

def onText : DAtom → Option Bool
  | .any | .text => some true
  | .plain | .value (.text ..) => none
  | _ => some false

/-- The truth value of an atom if it is the same for all elements of sort s -/
def onSort (s : String) : DAtom → Option Bool
  | .any => some true
  | .sort t => some (t == s)
  | .dle t _ | .dge t _ => if t == s then none else some false
  | .value (.disc t _) => if t == s then none else some false
  | _ => some false

/-- Some literal is false for every value of a class -/
def constFalse (f : DAtom → Option Bool) (ls : List DLit) : Bool := ls.any fun l => f l.2 == some (!l.1)

theorem constFalse_sound {f : DAtom → Option Bool} {ls : List DLit} {v : Value}
    (hf : ∀ a b, f a = some b → a.mem v = b) (h : constFalse f ls = true) : holdsAll ls v = false := by
  simp only [constFalse, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨b, a⟩, hl, h⟩ := h
  cases hh : holdsAll ls v with
  | false => rfl
  | true =>
    have h1 := holdsAll_mem hh hl
    have h2 := hf _ _ h
    simp only at h2
    rw [h1] at h2
    cases b <;> simp at h2

/-- Lower and upper bounds that a number satisfying the literals must respect -/
def numLo (ls : List DLit) : List Rat := ls.filterMap fun
  | (true, .ge _ q) | (false, .le _ q) => some q
  | _ => none
def numHi (ls : List DLit) : List Rat := ls.filterMap fun
  | (true, .le _ q) | (false, .ge _ q) => some q
  | _ => none

def timeLo (ls : List DLit) : List Rat := ls.filterMap fun
  | (true, .tge _ q) | (false, .tle _ q) => some q
  | _ => none
def timeHi (ls : List DLit) : List Rat := ls.filterMap fun
  | (true, .tle _ q) | (false, .tge _ q) => some q
  | _ => none

def discLo (s : String) (ls : List DLit) : List Int := ls.filterMap fun
  | (true, .dge t k) | (false, .dle t k) => if t == s then some k else none
  | _ => none
def discHi (s : String) (ls : List DLit) : List Int := ls.filterMap fun
  | (true, .dle t k) | (false, .dge t k) => if t == s then some k else none
  | _ => none

theorem notLe {q b : Rat} (h : ¬ q ≤ b) : b ≤ q := (Rat.le_total (a := b) (b := q)).resolve_right h

theorem numLo_sound {ls : List DLit} {q : Rat} (h : holdsAll ls (.num q) = true) :
    ∀ b ∈ numLo ls, b ≤ q := by
  intro b hb
  simp only [numLo, List.mem_filterMap] at hb
  obtain ⟨⟨p, a⟩, hl, he⟩ := hb
  have hm := holdsAll_mem h hl
  split at he <;> simp_all [DAtom.mem]
  · by_cases hq : q ≤ b
    · have := hm hq; rw [this.2]; exact Rat.le_refl
    · exact notLe hq

theorem numHi_sound {ls : List DLit} {q : Rat} (h : holdsAll ls (.num q) = true) :
    ∀ b ∈ numHi ls, q ≤ b := by
  intro b hb
  simp only [numHi, List.mem_filterMap] at hb
  obtain ⟨⟨p, a⟩, hl, he⟩ := hb
  have hm := holdsAll_mem h hl
  split at he <;> simp_all [DAtom.mem]
  · by_cases hq : b ≤ q
    · have := hm hq; rw [this.2]; exact Rat.le_refl
    · exact notLe hq

theorem timeLo_sound {ls : List DLit} {q : Rat} {z} (h : holdsAll ls (.time q z) = true) :
    ∀ b ∈ timeLo ls, b ≤ q := by
  intro b hb
  simp only [timeLo, List.mem_filterMap] at hb
  obtain ⟨⟨p, a⟩, hl, he⟩ := hb
  have hm := holdsAll_mem h hl
  split at he <;> simp_all [DAtom.mem]
  · by_cases hq : q ≤ b
    · have := hm hq; rw [this.2]; exact Rat.le_refl
    · exact notLe hq

theorem timeHi_sound {ls : List DLit} {q : Rat} {z} (h : holdsAll ls (.time q z) = true) :
    ∀ b ∈ timeHi ls, q ≤ b := by
  intro b hb
  simp only [timeHi, List.mem_filterMap] at hb
  obtain ⟨⟨p, a⟩, hl, he⟩ := hb
  have hm := holdsAll_mem h hl
  split at he <;> simp_all [DAtom.mem]
  · by_cases hq : b ≤ q
    · have := hm hq; rw [this.2]; exact Rat.le_refl
    · exact notLe hq

theorem discLo_sound {ls : List DLit} {s : String} {k : Int} (h : holdsAll ls (.disc s k) = true) :
    ∀ b ∈ discLo s ls, b ≤ k := by
  intro b hb
  simp only [discLo, List.mem_filterMap] at hb
  obtain ⟨⟨p, a⟩, hl, he⟩ := hb
  have hm := holdsAll_mem h hl
  split at he <;> simp_all [DAtom.mem]
  omega

theorem discHi_sound {ls : List DLit} {s : String} {k : Int} (h : holdsAll ls (.disc s k) = true) :
    ∀ b ∈ discHi s ls, k ≤ b := by
  intro b hb
  simp only [discHi, List.mem_filterMap] at hb
  obtain ⟨⟨p, a⟩, hl, he⟩ := hb
  have hm := holdsAll_mem h hl
  split at he <;> simp_all [DAtom.mem]
  omega

/-- The largest finite range that is searched value by value -/
def limit : Int := 4096

/-- No integer in [lo, hi] satisfies the literals (as the value `f z`) -/
def noneIn (ls : List DLit) (f : Int → Value) (lo hi : Int) : Bool :=
  decide (hi - lo ≤ limit) && (List.range (hi - lo + 1).toNat).all fun i => !holdsAll ls (f (lo + i))

theorem noneIn_sound {ls : List DLit} {f : Int → Value} {lo hi z : Int} (h : noneIn ls f lo hi = true)
    (h1 : lo ≤ z) (h2 : z ≤ hi) : holdsAll ls (f z) = false := by
  simp only [noneIn, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  have := h.2 (z - lo).toNat (by omega)
  rwa [show lo + ((z - lo).toNat : Int) = z by omega] at this

def noNum (ls : List DLit) : Bool :=
  constFalse onNum ls || (ls.contains (true, .int) && ls.contains (false, .dec)) ||
  (numLo ls).any fun lo => (numHi ls).any fun hi =>
    decide (hi < lo) || (hi == lo && !holdsAll ls (.num lo)) ||
    (ls.contains (true, .int) && noneIn ls (fun z => .num z) lo.ceil hi.floor)

def noText (ls : List DLit) : Bool := constFalse onText ls

/-- The truth value of an atom if it is the same for all times -/
def onTime : DAtom → Option Bool
  | .any => some true
  | .time | .zoned | .tle .. | .tge .. | .value (.time ..) => none
  | _ => some false

/-- The truth value of an atom if it is the same for instant q in all time zones -/
def onInstant (q : Rat) : DAtom → Option Bool
  | .tle s b => some ((DAtom.tle s b).mem (.time q .none))
  | .tge s b => some ((DAtom.tge s b).mem (.time q .none))
  | a => onTime a

/-- No time zone fits instant q -/
def noZone (ls : List DLit) (q : Rat) : Bool :=
  (ls.contains (true, .zoned) || !holdsAll ls (.time q .none)) &&
  (ls.contains (false, .zoned) || ls.contains (true, .time)) &&
  (ls.contains (false, .zoned) || (List.range 1681).all fun i => !holdsAll ls (.time q (.offset (i - 840))))

def noTime (ls : List DLit) : Bool :=
  constFalse onTime ls || (timeLo ls).any fun lo => (timeHi ls).any fun hi =>
    decide (hi < lo) || (hi == lo && (constFalse (onInstant lo) ls || noZone ls lo))

/-- The sorts named by a positive literal; a discrete value must belong to each of them -/
def sorts (ls : List DLit) : List String := ls.filterMap fun
  | (true, .sort s) | (true, .dle s _) | (true, .dge s _) => some s
  | _ => none

/-- The truth value of an atom if it is the same for all discrete values -/
def onDisc : DAtom → Option Bool
  | .any => some true
  | .sort _ | .dle .. | .dge .. | .value (.disc ..) => none
  | _ => some false

def noDisc (ls : List DLit) : Bool :=
  constFalse onDisc ls || (sorts ls).any fun s => constFalse (onSort s) ls ||
    (discLo s ls).any fun lo => (discHi s ls).any fun hi => noneIn ls (.disc s) lo hi

theorem int_dec {q : Rat} (h : q.den = 1) : DAtom.isDec q = true := by
  simp [DAtom.isDec, h, Nat.mod_one]

theorem eq_intCast {q : Rat} (h : q.den = 1) : q = ((q.num : Int) : Rat) := by
  apply Rat.ext <;> simp [h]

theorem noNum_sound {ls : List DLit} (h : noNum ls = true) (q : Rat) : holdsAll ls (.num q) = false := by
  cases hh : holdsAll ls (.num q) with
  | false => rfl
  | true =>
    simp only [noNum, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem,
      decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h
    rcases h with (h | ⟨hi, hd⟩) | ⟨lo, hlo, hi, hhi, (h | ⟨rfl, h⟩) | ⟨hint, h⟩⟩
    · have := constFalse_sound (v := .num q) (by
        intro a b hab
        cases a <;> simp_all [onNum, DAtom.mem]
        split at hab <;> simp_all) h
      rw [hh] at this; exact this
    · have h1 := holdsAll_mem hh hi
      have h2 := holdsAll_mem hh hd
      simp only [DAtom.mem, beq_iff_eq] at h1 h2
      rw [int_dec h1] at h2; exact h2
    · have := Rat.le_trans (numLo_sound hh _ hlo) (numHi_sound hh _ hhi)
      exact absurd h (Rat.not_lt.2 this)
    · have := Rat.le_antisymm (numLo_sound hh _ hlo) (numHi_sound hh _ hhi)
      rw [← this, h] at hh; exact hh.symm
    · have h1 := holdsAll_mem hh hint
      simp only [DAtom.mem, beq_iff_eq] at h1
      have he := eq_intCast h1
      have hl := numLo_sound hh _ hlo
      have hu := numHi_sound hh _ hhi
      rw [he] at hl hu
      have := noneIn_sound h (Rat.ceil_le_iff.2 hl) (Rat.le_floor_iff.2 hu)
      rw [← he, hh] at this; exact this

theorem noText_sound {ls : List DLit} (h : noText ls = true) (s l : String) :
    holdsAll ls (.text s l) = false :=
  constFalse_sound (by
    intro a b hab
    cases a <;> simp_all [onText, DAtom.mem]
    split at hab <;> simp_all) h

theorem onTime_sound (q : Rat) (z) (a : DAtom) (b) (hab : onTime a = some b) : a.mem (.time q z) = b := by
  cases a <;> simp_all [onTime, DAtom.mem]
  split at hab <;> simp_all

theorem noZone_sound {ls : List DLit} {q : Rat} (h : noZone ls q = true) (z) : holdsAll ls (.time q z) = false := by
  cases hh : holdsAll ls (.time q z) with
  | false => rfl
  | true =>
    simp only [noZone, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true',
      List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases z with
    | none =>
      rcases h1 with h1 | h1
      · have := holdsAll_mem hh h1
        simp [DAtom.mem] at this
      · rw [h1] at hh; exact hh.symm
    | offset m =>
      have nz : (false, DAtom.zoned) ∉ ls := fun hm => by
        have := holdsAll_mem hh hm
        simp [DAtom.mem] at this
      have hv := holdsAll_mem hh (h2.resolve_left nz)
      simp [DAtom.mem] at hv
      have := h3.resolve_left nz (m + 840).toNat (by omega)
      rw [show (((m + 840).toNat : Nat) : Int) - 840 = m by omega, hh] at this
      exact this

theorem noTime_sound {ls : List DLit} (h : noTime ls = true) (q : Rat) (z) :
    holdsAll ls (.time q z) = false := by
  cases hh : holdsAll ls (.time q z) with
  | false => rfl
  | true =>
    simp only [noTime, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h | ⟨lo, hlo, hi, hhi, h | ⟨rfl, h⟩⟩
    · have := constFalse_sound (onTime_sound q z) h
      rw [hh] at this; exact this
    · have := Rat.le_trans (timeLo_sound hh _ hlo) (timeHi_sound hh _ hhi)
      exact absurd h (Rat.not_lt.2 this)
    · have he := Rat.le_antisymm (timeLo_sound hh _ hlo) (timeHi_sound hh _ hhi)
      subst he
      rcases h with h | h
      · have := constFalse_sound (v := .time hi z) (by
          intro a b hab
          cases a <;> simp only [onInstant] at hab <;> first
            | exact onTime_sound _ z _ _ hab
            | simpa [DAtom.mem] using hab) h
        rw [hh] at this; exact this
      · rw [noZone_sound h z] at hh; exact hh.symm

theorem noDisc_sound {ls : List DLit} (h : noDisc ls = true) (s : String) (k : Int) :
    holdsAll ls (.disc s k) = false := by
  cases hh : holdsAll ls (.disc s k) with
  | false => rfl
  | true =>
    simp only [noDisc, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨t, ht, h⟩
    · have := constFalse_sound (v := .disc s k) (by
        intro a b hab
        cases a <;> simp_all [onDisc, DAtom.mem]
        split at hab <;> simp_all) h
      rw [hh] at this; exact this
    · have hts : t = s := by
        simp only [sorts, List.mem_filterMap] at ht
        obtain ⟨⟨p, a⟩, hl, he⟩ := ht
        have hm := holdsAll_mem hh hl
        split at he <;> simp_all [DAtom.mem]
      subst hts
      rcases h with h | ⟨lo, hlo, hi, hhi, h⟩
      · have := constFalse_sound (v := .disc t k) (by
          intro a b hab
          cases a <;> simp_all [onSort, DAtom.mem]
          all_goals (repeat split at hab) <;> simp_all) h
        rw [hh] at this; exact this
      · have := noneIn_sound h (discLo_sound hh _ hlo) (discHi_sound hh _ hhi)
        rw [hh] at this; exact this

end Refute

/-- The literals contradict each other: a named value fails, two literals are opposite, or each
class of values is excluded -/
def refute (ls : List DLit) : Bool :=
  ls.any (fun l => match l with | (true, .value v) => !holdsAll ls v | _ => false) ||
  ls.any (fun l => ls.contains (!l.1, l.2)) ||
  (Refute.noNum ls && Refute.noText ls && Refute.noDisc ls && Refute.noTime ls)

theorem refute_sound {ls : List DLit} (h : refute ls = true) (v : Value) : holdsAll ls v = false := by
  cases hh : holdsAll ls v with
  | false => rfl
  | true =>
    simp only [refute, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem] at h
    rcases h with (⟨⟨b, a⟩, hl, h⟩ | ⟨⟨b, a⟩, hl, h⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · split at h
      · rename_i w heq
        cases heq
        have := holdsAll_mem hh hl
        simp only [DAtom.mem, beq_iff_eq] at this
        subst this
        simp [hh] at h
      · simp at h
    · have e1 := holdsAll_mem hh hl
      have e2 := holdsAll_mem hh h
      rw [e1] at e2; cases b <;> simp at e2
    · cases v with
      | num q => rw [Refute.noNum_sound h1] at hh; exact hh.symm
      | text s l => rw [Refute.noText_sound h2] at hh; exact hh.symm
      | disc s k => rw [Refute.noDisc_sound h3] at hh; exact hh.symm
      | time q z => rw [Refute.noTime_sound h4] at hh; exact hh.symm

/-- Up to n values that satisfy the literals, for building models. Unproved: a value it misses can
only lead to "unknown", and the model checker tests the values it returns. If it returns fewer than
n values, the range is usually finite and these are all. -/
def candidates (ls : List DLit) (n : Nat) : List Value :=
  let best {α} (f : α → α → Bool) (l : List α) : Option α := l.foldl (fun b x => match b with
    | some y => if f x y then some x else b
    | none => some x) none
  let fromTo (lo hi : Option Int) : List Int :=
    let m := n + ls.length + 2
    match lo, hi with
    | some a, some b => (List.range (min (max Refute.limit.toNat m) (b - a + 1).toNat)).map (a + Int.ofNat ·)
    | some a, none => (List.range m).map (a + Int.ofNat ·)
    | none, some b => (List.range m).map (b - Int.ofNat ·)
    | none, none => (List.range m).map Int.ofNat
  let named := ls.filterMap fun | (true, .value v) => some v | _ => none
  if !named.isEmpty then (named.filter (holdsAll ls)).eraseDups.take n else
  let lo := best (fun a b => decide (b < a)) (Refute.numLo ls)
  let hi := best (fun a b => decide (a < b)) (Refute.numHi ls)
  let ints := fun (_ : Unit) => (fromTo (lo.map (·.ceil)) (hi.map (·.floor))).map fun (z : Int) => Value.num (z : Rat)
  -- Decimals and thirds strictly between the bounds
  let a := lo.getD ((hi.getD 1) - 1)
  let b := hi.getD (a + 1)
  let m := n + ls.length + 1
  let dens := fun (_ : Unit) => (List.range m).flatMap fun i =>
    [Value.num (a + (b - a) / 2 ^ (i + 1)), Value.num (a + (b - a) / (3 * 2 ^ i))]
  let sorts := fun (_ : Unit) => (Refute.sorts ls ++ ["boolean"]).eraseDups.flatMap fun s =>
    let (l, h) := (best (fun a b => decide (b < a)) (Refute.discLo s ls),
      best (fun a b => decide (a < b)) (Refute.discHi s ls))
    (fromTo l h).map (Value.disc s)
  let texts := fun (_ : Unit) => (List.range m).flatMap fun i => [Value.text s!"v{i}" "", Value.text s!"v{i}" "en"]
  let lo' := best (fun a b => decide (b < a)) (Refute.timeLo ls)
  let hi' := best (fun a b => decide (a < b)) (Refute.timeHi ls)
  let a := lo'.getD ((hi'.getD 1) - 1)
  let b := hi'.getD (a + 1)
  -- The zone 841 is not in the range `time`. It stands for values of datatypes that have no atoms.
  let instants := fun (_ : Unit) => (List.range m).map (fun i => a + (b - a) / 2 ^ (i + 1)) ++ [a, b]
  let times := fun (_ : Unit) => (instants ()).flatMap (fun q => [Value.time q .none, Value.time q (.offset 0), Value.time q (.offset 841)]) ++
    (if a == b then (List.range (min m 840)).map fun i => Value.time a (.offset (Int.ofNat i + 1)) else [])
  let ends := fun (_ : Unit) => (lo.toList ++ hi.toList).map Value.num
  -- One class of values at a time, and no more than needed: this runs for every data node
  [texts, ints, ends, dens, sorts, times].foldl (fun acc f =>
    if acc.length ≥ n then acc else
    (f ()).foldl (fun acc v =>
      if acc.length < n && holdsAll ls v && !acc.contains v then acc ++ [v] else acc) acc) []

end Dali
