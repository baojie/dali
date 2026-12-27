import pathlib
root = pathlib.Path('src')
def rep(f, old, new, n=1):
    p = root/f
    s = p.read_text()
    assert s.count(old) == n, (f, old, s.count(old))
    p.write_text(s.replace(old, new))

(root/'Dali/Abl.lean').write_text('''/-! Ablation switches (experiment copy only). `DALI_OFF=a,b` turns optimizations off in compiled code;
the kernel sees every switch as off = false. -/
namespace Dali

initialize ablOff : List String ← do
  return ((← IO.getEnv "DALI_OFF").getD "").splitOn ","

def offImpl (n : String) : Bool := ablOff.contains n

@[implemented_by offImpl] def off (_ : String) : Bool := false

end Dali
''')
p = root/'Dali/Data.lean'
s = p.read_text()
i = s.find('\nimport ')
if s.startswith('import '):
    p.write_text('import Dali.Abl\n' + s)
else:
    assert i >= 0 and i < 5
    p.write_text('import Dali.Abl\n' + s)

A = 'Dali/Absorb.lean'
rep(A, '  let first (f : Concept → Option Move) : Option Move := S.findSome? f\n',
       '  if off "absorb" then (if S.contains .bot then Move.stop else .gci) else\n  let first (f : Concept → Option Move) : Option Move := S.findSome? f\n')

H = 'Dali/SHI.lean'
rep(H, 'if memo then { T := T.index, X := FCtx.make K T true, sound := fun h => TB.index_sound (KB.absorb_sound h), rel := Graph.RelIdx.make K, dix := DefIdx.make K.defs }',
       'if memo && !off "index" then { T := T.index, X := FCtx.make K T (!off "tables"), sound := fun h => TB.index_sound (KB.absorb_sound h), rel := Graph.RelIdx.make K, dix := DefIdx.make K.defs }\n  else if memo then { T, X := FCtx.make K T (!off "tables"), sound := KB.absorb_sound, rel := Graph.RelIdx.make K, dix := DefIdx.make K.defs }')
rep(H, 'let few := pairs.length < 500', 'let few := off "apart" || pairs.length < 500')
rep(H, 'if !memo then (nodes.findSome?', 'if !memo || off "scan" then (nodes.findSome?')
rep(H, '    let v : View := { lab, par, adj, st }\n', '    let v : View := if off "incview" then g.view m else { lab, par, adj, st }\n    let st := v.st\n')
rep(H, 'if made.isEmpty then none else', 'if made.isEmpty && !off "backjump" then none else')
rep(H, 'if L.tab.isEmpty then none else new.findSome?', 'if off "learn" || L.tab.isEmpty then none else new.findSome?')
rep(H, 'if new.isEmpty then s else { s with hot', 'if off "hot" || new.isEmpty then s else { s with hot')
rep(H, '      | .all r c => (L.find? fun\n', '      | .all r c => if off "early" then none else (L.find? fun\n')
rep(H, 'sub := K.rbox.inv.isEmpty && K.rbox.chains.isEmpty }', 'sub := !off "anywhere" && K.rbox.inv.isEmpty && K.rbox.chains.isEmpty }')
rep(H, 'if X.easy && a.generates', 'if X.easy && !off "sideorder" && a.generates')
rep(H, 'let (ors, q) := scan X.memo live nodes (q := s.unit) fun i =>', 'let (ors, q) := if off "unit" then (none, s.unit) else scan X.memo live nodes (q := s.unit) fun i =>')
rep(H, 'let nodes := if X.memo then all.filter', 'let nodes := if X.memo && !off "sleep" then all.filter')
rep(H, 'if X.memo && (a matches .done) && s.awake', 'if X.memo && !off "sleep" && (a matches .done) && s.awake')
rep(H, 'fun y => c == .top || trueIn v.lab[y]! c)', 'fun y => if off "truein" then v.lab[y]!.contains c else c == .top || trueIn v.lab[y]! c)')

G = 'Dali/Graph.lean'
rep(G, 'def relevant (K : KB) (g : Graph) : KB := relevantRef K g\n', '''def relevant (K : KB) (g : Graph) : KB := relevantRef K g

def relevantImpl (K : KB) (g : Graph) : KB :=
  if off "relevant" then K
  else if off "labelset" then
    { K with gcis := K.gcis.filter fun p => mayHold g p.1,
             defs := K.defs.filter fun p => mayHold g (.atom p.1) || mayHold g p.2 }
  else relevantRef K g

attribute [implemented_by relevantImpl] relevant
''')
p = root/'Dali/Graph.lean'
s = p.read_text()
head = 'def check (K : KB) (g : Graph) : Bool :=\n  let K\' := relevant K g\n'
assert s.count(head) == 1
a = s.index(head)
b = s.index('\n\n', a)
body = s[a:b].replace('def check ', 'def checkImpl ').replace('if g.n < 8 then', 'if off "indexed" || g.n < 8 then')
s = s[:b] + '\n\n' + body + '\n\nattribute [implemented_by checkImpl] check' + s[b:]
p.write_text(s)

C = 'Dali/Classify.lean'
rep(C, '  let mut cand := cand\n  let n := names.size\n', '  if off "refine" then return cand\n  let mut cand := cand\n  let n := names.size\n')
rep(C, 'let known := if names[a]! == "TOP" then anyNode else names[a]! != "BOTTOM" && seen.contains names[a]!',
       'let known := if off "seen" then models.any (fun m => (m.witness c).isSome)\n      else if names[a]! == "TOP" then anyNode else names[a]! != "BOTTOM" && seen.contains names[a]!')
rep(C, 'let order := (Array.range n).qsort fun i j =>\n    count[i]! < count[j]! || (count[i]! == count[j]! && i < j)',
       'let order := if off "traversal" then Array.range n else (Array.range n).qsort fun i j =>\n    count[i]! < count[j]! || (count[i]! == count[j]! && i < j)')
rep(C, 'sub := sub.set! a (sub[a]!.zipWith (· || ·) sub[b]!)\n          continue',
       'sub := if off "traversal" then sub.modify a (·.set! b true) else sub.set! a (sub[a]!.zipWith (· || ·) sub[b]!)\n          continue')
rep(C, '| .yes _ => sub := sub.set! a (sub[a]!.zipWith (· || ·) sub[b]!)',
       '| .yes _ => sub := if off "traversal" then sub.modify a (·.set! b true) else sub.set! a (sub[a]!.zipWith (· || ·) sub[b]!)')
rep(C, 'if (told? K c d).isSome then', 'if !off "told" && (told? K c d).isSome then')
rep(C, 'if K.defs.length + K.gcis.length ≤ 64 then', 'if !off "merge" && K.defs.length + K.gcis.length ≤ 64 then')
rep(C, '|| !K.splitOKB then', '|| !K.splitOKB || off "split" then')

O = 'OwlBench.lean'
rep(O, 'let h := classify k.define names', 'let h := classify (if off "define" then k else k.define) names')
rep(O, 'let first := run k.define', 'let first := run (if off "define" then k else k.define)')
rep(O, '    let ((k, names), st) := (do return', '    if off "intern" then return classifyNames k names #[]\n    let ((k, names), st) := (do return')
rep(O, 'let name := fun (a : String) => if special a then a else', 'let name := fun (a : String) => if special a || orig.isEmpty then a else')

# v0.47: the search checks its models with `checkIdx`, so the three checker switches must act there too.
p = root/'Dali/Index.lean'
s = p.read_text()
head = 'def checkIdx (K : KB) (ix : RelIdx K) (g : Graph) : Bool := checkOn (ix.relevant g) g\n'
assert s.count(head) == 1
s = s.replace(head, head + '''
def checkIdxImpl (K : KB) (ix : RelIdx K) (g : Graph) : Bool :=
  if off "relevant" || off "labelset" then check K g
  else if off "indexed" then referenceCheck (ix.relevant g) g
  else checkOn (ix.relevant g) g

attribute [implemented_by checkIdxImpl] checkIdx
''')
p.write_text(s)
