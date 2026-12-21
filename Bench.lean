import Dali
open Dali

/-! DL'98 TBox benchmark: classify each `.tkb` and compare with its `.tree`.

Usage: `dalibench DIR [NAME…]`. With no names, every `NAME.tkb` in DIR that has a `NAME.tree`. -/

def setEqS (a b : List String) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

def normName (a : String) : String :=
  if KRSS.isTop a then "TOP" else if KRSS.isBot a then "BOTTOM" else a

/-- Compare the computed hierarchy with the expected entries; returns (matched, mismatch messages).
The `.tree` files leave out some names, typically synonyms (`(define-concept B A)`); Pellet's own
check only tests that the expected names are among the computed ones. Here the computed sets are
restricted to the names the `.tree` file mentions, and must then be equal. -/
def compare (h : Hier) (es : List KRSS.Entry) : Nat × List String := Id.run do
  let vocab := ("TOP" :: "BOTTOM" :: es.flatMap fun e => e.eq ++ e.parents ++ e.children.getD []).map normName
  let mut ok := 0
  let mut bad : List String := []
  for e in es do
    let eq := e.eq.map normName
    let c := eq.head!
    match h.idx c with
    | none => bad := s!"{c}: not a concept name of the TBox" :: bad
    | some i =>
      let names (l : List Nat) := (l.map (h.names[·]!)).filter vocab.contains
      let ourEq := names (h.eqv i)
      let ourPar := names (h.parents i)
      let ourCh := names (h.children i)
      let mut msgs : List String := []
      if !setEqS ourEq eq then msgs := s!"equivalents {ourEq}, expected {eq}" :: msgs
      if !setEqS ourPar (e.parents.map normName) then
        msgs := s!"parents {ourPar}, expected {e.parents.map normName}" :: msgs
      match e.children with
      | some ch => if !setEqS ourCh (ch.map normName) then
          msgs := s!"children {ourCh}, expected {ch.map normName}" :: msgs
      | none => pure ()
      if msgs.isEmpty then ok := ok + 1 else bad := s!"{c}: {"; ".intercalate msgs}" :: bad
  return (ok, bad.reverse)

/-- Diagnose a documented tree discrepancy without changing the raw comparison.
Require both directions for each alias and recheck every row after expanding that
one equivalence class. No discrepancy is accepted on a match count alone. -/
def checkErratum (name : String) (K : KB) (h : Hier) (es : List KRSS.Entry) : Bool := Id.run do
  let group := match name with
    | "ckb-gcis" => ["VEHICLE", "LICENSED-VEHICLE"]
    | "fss-gcis" => ["ACTION", "PRODUCTION", "USE"]
    | _ => []
  let a :: rest := group | return false
  let proved := fun x y => match isSubI K (.atom x) (.atom y) with
    | .yes _ => true
    | _ => false
  unless rest.all (fun b => proved a b && proved b a) do return false
  let expand := fun (xs : List String) =>
    if xs.any group.contains then (xs ++ group).eraseDups else xs
  let normalized := es.map fun e => { e with
    eq := expand e.eq, parents := expand e.parents, children := e.children.map expand }
  return (compare h normalized).2.isEmpty

def runOne (dir name : String) (verbose : Bool) : IO Unit := do
  -- some files are Latin-1, not UTF-8
  let read (f : String) : IO String := do
    let b ← IO.FS.readBinFile f
    match String.fromUTF8? b with
    | some s => pure s
    | none => pure (String.ofList (b.toList.map fun u => Char.ofNat u.toNat))
  let src ← read s!"{dir}/{name}.tkb"
  let tree ← read s!"{dir}/{name}.tree"
  let (K, names, skipped) := KRSS.readTBox src
  let es := KRSS.readTree tree
  let extra := (KRSS.treeNames es).map normName |>.filter fun a => a != "TOP" && a != "BOTTOM" && !names.contains a
  let t ← IO.monoMsNow
  let h := classify K (names ++ extra.eraseDups)
  let (ok, bad) := compare h es
  let dt := (← IO.monoMsNow) - t
  let s := h.stats
  IO.println s!"{name}: {names.length} names, {K.defs.length} definitions, {K.gcis.length} GCIs; entries correct {ok}/{es.length}; undecided {s.unknown}; {s.satTests} sat tests, {s.subTests} subsumption tests, {s.models} checked models; {s.satHits} cache hits, {s.told} told, {s.merged} merges; {dt} ms"
  let answer := if !skipped.isEmpty then "unsupported" else if s.unknown > 0 then "unknown" else if bad.isEmpty then "true" else "false"
  IO.println s!"RESULT\t{name}\ttrue\t{answer}\t{dt}\t{if answer == "true" || answer == "false" then "proof+model" else "none"}"
  if answer == "false" && checkErratum name K h es then
    IO.println s!"ERRATUM\t{name}\tchecked equivalence\t{es.length}/{es.length} after alias expansion"
  if !skipped.isEmpty then IO.println s!"  skipped forms: {skipped}"
  if verbose then
    for m in bad do IO.println s!"  {m}"
    for u in h.unk.take 10 do IO.println s!"  undecided: {u}"
  (← IO.getStdout).flush

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.eprintln "usage: dalibench DIR [-v] [NAME…]"; return 1
  | dir :: rest =>
    let verbose := rest.contains "-v"
    let rest := rest.filter (· != "-v")
    let names ← if rest.isEmpty then do
        let es ← System.FilePath.readDir dir
        let tkb := es.filterMap fun e => if e.fileName.endsWith ".tkb" then some (e.fileName.dropEnd 4).toString else none
        let tkb ← tkb.filterM fun n => System.FilePath.pathExists s!"{dir}/{n}.tree"
        pure (tkb.qsort (· < ·)).toList
      else pure rest
    for n in names do runOne dir n verbose
    return 0
