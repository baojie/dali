import Dali.KB

/-!
# KRSS reader (v0.7)

KRSS is the Lisp-style syntax used by the DL'98 systems comparison (and later by the Pellet test
data): `.tkb` files hold a TBox, `.tree` files the expected classification. This file reads both.
No proofs are needed here: the parser only produces a `KB`, and every answer about that `KB`
carries its own proof or checked model.

TBox forms:

| KRSS | Meaning |
|---|---|
| `(define-primitive-concept A C)` | A ⊑ C (C optional) |
| `(define-concept A C)` | A ≡ C |
| `(define-disjoint-primitive-concept A (g…) C)` | A ⊑ C, and A is disjoint from every other concept in a shared group g |
| `(implies C D)` | C ⊑ D |
| `(disjoint A B …)` | pairwise disjoint |
| `(define-primitive-role r :parents s :transitive T :inverse s :domain C :range C)` | role axioms |
| `(define-primitive-attribute r …)` | as a role, and functional: ⊤ ⊑ ≤1 r.⊤ |

Concepts: `top`, `bottom`, names, `(not C)`, `(and …)`, `(or …)`, `(some r [C])`, `(all r C)`,
`(at-least n r [C])`, `(at-most n r [C])`, `(exactly n r [C])`. Concrete domains are only
approximated: `(a f)` is ≥1 f.⊤ with f functional, and `(min f n)`, `(max f n)` become ∀f.N for
an uninterpreted name N. A role is a name or `(inv r)`;
`(inv r)` is the declared inverse of r if there is one, and otherwise a fresh name `r⁻` declared as
the inverse of r. As in Lisp, unquoted symbols are case-insensitive (they are read in upper case);
`|…|` quotes a name and keeps its case; `;` and `#| … |#` are comments.
-/

namespace Dali.KRSS
open Concept

inductive SExp where
  | sym (s : String)
  | list (l : List SExp)
  deriving Inhabited, Repr

/-! ## Reading s-expressions -/

inductive Tok where
  | lp | rp | sym (s : String)
  deriving Inhabited, BEq

def isDelim (c : Char) : Bool := c == '(' || c == ')' || c.isWhitespace || c == ';' || c == '|'

partial def tokenize (cs : List Char) (acc : Array Tok) : Array Tok :=
  match cs with
  | [] => acc
  | '(' :: r => tokenize r (acc.push .lp)
  | ')' :: r => tokenize r (acc.push .rp)
  | ';' :: r => tokenize (r.dropWhile (· != '\n')) acc
  | '#' :: '|' :: r =>
    let rec skip : List Char → List Char
      | '|' :: '#' :: r => r
      | _ :: r => skip r
      | [] => []
    tokenize (skip r) acc
  | '|' :: r =>
    let name := r.takeWhile (· != '|')
    tokenize ((r.dropWhile (· != '|')).drop 1) (acc.push (.sym (String.ofList name)))
  | '\'' :: r => tokenize r acc
  | c :: r =>
    if c.isWhitespace then tokenize r acc
    else
      let w := (c :: r).takeWhile (!isDelim ·)
      -- Lisp symbols: unquoted names are case-insensitive
      tokenize ((c :: r).dropWhile (!isDelim ·)) (acc.push (.sym (String.ofList w).toUpper))

/-- Parse a sequence of s-expressions; unbalanced input is closed silently -/
partial def parseSeq (ts : List Tok) (acc : Array SExp) : Array SExp × List Tok :=
  match ts with
  | [] => (acc, [])
  | .rp :: r => (acc, r)
  | .lp :: r => let (l, r) := parseSeq r #[]; parseSeq r (acc.push (.list l.toList))
  | .sym s :: r => parseSeq r (acc.push (.sym s))

def parse (s : String) : List SExp :=
  let rec top (ts : List Tok) (acc : Array SExp) (n : Nat) : Array SExp :=
    match n, ts with
    | 0, _ | _, [] => acc
    | n+1, .rp :: r => top r acc n
    | n+1, ts => let (l, r) := parseSeq ts #[]; top r (acc ++ l) n
  (top (tokenize s.toList #[]).toList #[] (s.length + 1)).toList

/-! ## TBoxes -/

def SExp.kw : SExp → String
  | .sym s => s.toUpper
  | _ => ""

def SExp.name : SExp → String
  | .sym s => s
  | _ => ""

def isTop (s : String) : Bool := ["TOP", "*TOP*", ":TOP", "THING"].contains s.toUpper
def isBot (s : String) : Bool := ["BOTTOM", "*BOTTOM*", "NOTHING"].contains s.toUpper

structure St where
  defs : Array (String × Concept) := #[]
  gcis : Array (Concept × Concept) := #[]
  incl : Array (Role × Role) := #[]
  trans : Array Role := #[]
  inv : Array (Role × Role) := #[]
  /-- Concept names in order of appearance in definitions -/
  names : Array String := #[]
  /-- Disjointness groups: (group, concept) -/
  groups : Array (String × String) := #[]
  /-- Forms that were not understood -/
  skipped : Array String := #[]

/-- The inverse of a role name: the declared one, or a fresh `r⁻` -/
def invOf (inv : Array (Role × Role)) (r : Role) : Role :=
  match inv.find? (·.1 == r) with
  | some p => p.2
  | none => match inv.find? (·.2 == r) with
    | some p => p.1
    | none => r ++ "⁻"

def role (inv : Array (Role × Role)) : SExp → Role
  | .sym s => s
  | .list [k, r] => if k.kw == "INV" || k.kw == "INVERSE" then invOf inv (role inv r) else "?"
  | _ => "?"

/-- The features written `(a f)`: functional -/
partial def features : SExp → List Role
  | .list [k, .sym f] => if k.kw == "A" then [f] else []
  | .list l => l.flatMap features
  | _ => []

/-- The roles written `(inv r)`, which may need a fresh inverse declaration -/
partial def invRoles : SExp → List Role
  | .list [k, .sym r] => if k.kw == "INV" || k.kw == "INVERSE" then [r] else []
  | .list l => l.flatMap invRoles
  | _ => []

def conjL : List Concept → Concept
  | [] => .top
  | [c] => c
  | c :: cs => .and c (conjL cs)

def disjL : List Concept → Concept
  | [] => .bot
  | [c] => c
  | c :: cs => .or c (disjL cs)

partial def concept (inv : Array (Role × Role)) : SExp → Concept
  | .sym s => if isTop s then .top else if isBot s then .bot else .atom s
  | .list (k :: args) =>
    let c := concept inv
    let num (s : SExp) : Nat := s.name.toNat?.getD 0
    let filler (l : List SExp) : Concept := match l with | [d] => c d | _ => .top
    match k.kw, args with
    | "NOT", [d] => .neg (c d)
    | "AND", ds => conjL (ds.map c)
    | "OR", ds => disjL (ds.map c)
    | "SOME", r :: l => .ex (role inv r) (filler l)
    | "ALL", [r, d] => .all (role inv r) (c d)
    | "AT-LEAST", n :: r :: l | "ATLEAST", n :: r :: l =>
      .atLeast (num n) (role inv r) (filler l)
    | "AT-MOST", n :: r :: l | "ATMOST", n :: r :: l =>
      .atMost (num n) (role inv r) (filler l)
    | "EXACTLY", n :: r :: l =>
      .and (.atLeast (num n) (role inv r) (filler l)) (.atMost (num n) (role inv r) (filler l))
    | "TOP", [] => .top
    | "BOTTOM", [] => .bot
    -- Concrete domains (datamont-gcis-cd), approximated: `(a f)` says the feature f has a value;
    -- `(min f n)`, `(max f n)`, `(= f n)` become uninterpreted names for the value of f, so
    -- interactions between numeric bounds are not seen
    | "A", [f] => .atLeast 1 (role inv f) .top
    | "MIN", [f, n] | ">=", [f, n] => .all (role inv f) (.atom s!"[>= {n.name}]")
    | "MAX", [f, n] | "<=", [f, n] => .all (role inv f) (.atom s!"[<= {n.name}]")
    | "=", [f, n] => .all (role inv f) (.atom s!"[= {n.name}]")
    | _, _ => .atom ("?" ++ k.name)
  | _ => .top

def St.addName (st : St) (a : String) : St :=
  if st.names.contains a then st else { st with names := st.names.push a }

/-- Options of a role definition, as keyword–value pairs -/
def opts : List SExp → List (String × SExp)
  | k :: v :: r => (k.kw.drop 1 |>.toString, v) :: opts r
  | _ => []

/-- First pass: role declarations -/
def roleForm (st : St) (form : SExp) : St :=
  match form with
  | .list (k :: .sym r :: rest) =>
    let kw := k.kw
    if ["DEFINE-PRIMITIVE-ROLE", "DEFINE-ROLE", "DEFPRIMROLE", "DEFINE-PRIMITIVE-ATTRIBUTE",
        "DEFINE-ATTRIBUTE", "DEFPRIMATTRIBUTE"].contains kw then
      let st := (opts rest).foldl (fun st (o, v) =>
        match o, v with
        | "PARENTS", .list ps => { st with incl := st.incl ++ (ps.filter (·.kw != "NIL")).toArray.map (r, ·.name) }
        | "PARENTS", .sym p => if p.toUpper == "NIL" then st else { st with incl := st.incl.push (r, p) }
        | "PARENT", .sym p => { st with incl := st.incl.push (r, p) }
        | "TRANSITIVE", .sym t => if t.toUpper == "T" then { st with trans := st.trans.push r } else st
        | "INVERSE", .sym s => { st with inv := st.inv.push (r, s) }
        | _, _ => st) st
      st
    else st
  | _ => st

/-- Second pass: everything else -/
def form (st : St) (f : SExp) : St :=
  let c := concept st.inv
  match f with
  | .list (k :: args) =>
    match k.kw, args with
    | "DEFINE-PRIMITIVE-CONCEPT", [.sym a] | "DEFPRIMCONCEPT", [.sym a] => st.addName a
    | "DEFINE-PRIMITIVE-CONCEPT", [.sym a, d] | "DEFPRIMCONCEPT", [.sym a, d] =>
      let st := st.addName a
      if d.kw == "NIL" then st else { st with gcis := st.gcis.push (.atom a, c d) }
    | "DEFINE-CONCEPT", [.sym a, d] | "DEFCONCEPT", [.sym a, d] =>
      { st.addName a with defs := st.defs.push (a, c d) }
    | "DEFINE-DISJOINT-PRIMITIVE-CONCEPT", .sym a :: gs :: rest =>
      let st := st.addName a
      let gs := match gs with | .list l => l.map SExp.name | .sym g => [g]
      let st := { st with groups := st.groups ++ (gs.map (·, a)).toArray }
      match rest with
      | [d] => if d.kw == "NIL" then st else { st with gcis := st.gcis.push (.atom a, c d) }
      | _ => st
    | "IMPLIES", [d, e] | "IMPLIES_C", [d, e] => { st with gcis := st.gcis.push (c d, c e) }
    | "EQUIVALENT", [d, e] | "EQUAL_C", [d, e] =>
      { st with gcis := (st.gcis.push (c d, c e)).push (c e, c d) }
    | "DISJOINT", ds =>
      let cs := ds.map c
      let pairs := cs.zipIdx.flatMap fun (x, i) => (cs.drop (i + 1)).map (x, ·)
      { st with gcis := st.gcis ++ (pairs.map fun (x, y) => (x, .neg y)).toArray }
    | kw, .sym r :: rest =>
      if ["DEFINE-PRIMITIVE-ROLE", "DEFINE-ROLE", "DEFPRIMROLE", "DEFINE-PRIMITIVE-ATTRIBUTE",
          "DEFINE-ATTRIBUTE", "DEFPRIMATTRIBUTE"].contains kw then
        let functional := kw.endsWith "ATTRIBUTE"
        let st := if functional then { st with gcis := st.gcis.push (.top, .atMost 1 r .top) } else st
        (opts rest).foldl (fun st (o, v) =>
          match o with
          | "DOMAIN" => { st with gcis := st.gcis.push (.ex r .top, c v) }
          | "RANGE" => { st with gcis := st.gcis.push (.top, .all r (c v)) }
          | "FEATURE" => if v.kw == "T" then { st with gcis := st.gcis.push (.top, .atMost 1 r .top) } else st
          | _ => st) st
      else if kw == "PROGN" then st else { st with skipped := st.skipped.push kw }
    | "PROGN", _ => st
    | kw, _ => { st with skipped := st.skipped.push kw }
  | _ => st

/-- Read a KRSS TBox: the knowledge base, the concept names it defines, and the forms skipped -/
def readTBox (src : String) : KB × List String × List String :=
  let fs := parse src
  let st := fs.foldl roleForm {}
  -- fresh inverses for (inv r) without a declared inverse
  let st := (fs.flatMap invRoles).foldl (fun st r =>
    if st.inv.any (fun p => p.1 == r || p.2 == r) then st else { st with inv := st.inv.push (r, r ++ "⁻") }) st
  let st := fs.foldl form st
  let st := { st with gcis := st.gcis ++ ((fs.flatMap features).eraseDups.map fun f =>
    ((Concept.top, Concept.atMost 1 f .top))).toArray }
  -- disjointness groups
  let gs := st.groups.toList
  let disj := gs.zipIdx.flatMap fun ((g, a), i) =>
    ((gs.drop (i + 1)).filter fun (g', b) => g' == g && b != a).map fun (_, b) => (Concept.atom a, Concept.neg (.atom b))
  ({ defs := st.defs.toList, gcis := st.gcis.toList ++ disj.eraseDups,
     rbox := { incl := st.incl.toList, trans := st.trans.toList, inv := st.inv.toList } },
   st.names.toList, st.skipped.toList.eraseDups)

/-! ## Expected classifications (`.tree` files)

Each entry is `(C (P…) [(S…)])`: C is a name or a list of equivalent names, P its direct
superclasses and S its direct subclasses, each a name or a list of equivalent names (`NIL` for
none). Unsatisfiable names are in the class of `BOTTOM`. -/

structure Entry where
  eq : List String
  parents : List String
  children : Option (List String)
  deriving Inhabited

def flat : SExp → List String
  | .sym s => if s.toUpper == "NIL" then [] else [s]
  | .list l => l.flatMap fun | .sym s => (if s.toUpper == "NIL" then [] else [s]) | .list l' => l'.map SExp.name

def readTree (src : String) : List Entry :=
  (parse src).filterMap fun
    | .list (c :: p :: rest) => some {
        eq := match c with | .sym s => [s] | .list l => l.map SExp.name
        parents := flat p
        children := match rest with | [s] => some (flat s) | _ => none }
    | _ => none

/-- Include names that occur only as a parent or child, without their own tree row. -/
def treeNames (entries : List Entry) : List String :=
  (entries.flatMap fun e => e.eq ++ e.parents ++ e.children.getD []).eraseDups

end Dali.KRSS
