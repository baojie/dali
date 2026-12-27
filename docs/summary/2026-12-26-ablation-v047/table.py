import csv, statistics, pathlib
from collections import defaultdict
# ORE: round 2 (shuffled, three repeats); DL'98: round 1; OWL 2: round 2
O = defaultdict(dict)
for v, r, n, st, cpu in csv.reader(open('ore2.tsv'), delimiter='\t'): O[v, n][r] = (st, float(cpu))
D, O1 = {}, {}
for r in csv.reader(open('results.tsv'), delimiter='\t'):
    (D if r[1] == 'dl98' else O1)[r[0], r[2]] = (r[3], float(r[4]))
def ore(v):
    if v == 'refine':
        names = sorted({n for _, n in O1}); ok = [n for n in names if O1[v, n][0] == 'ok']
        med = lambda n: statistics.median(O1[b, n][1] for b in ('base', 'base2', 'base3'))
        return sum(O1[v, n][1] for n in ok) / sum(med(n) for n in ok), len(ok)
    names = sorted({n for _, n in O})
    ok = [n for n in names if all(s == 'ok' for s, _ in O[v, n].values())]
    com = [n for n in ok if all(s == 'ok' for s, _ in O['base', n].values())]
    med = lambda w, n: statistics.median(c for _, c in O[w, n].values())
    return sum(med(v, n) for n in com) / sum(med('base', n) for n in com), len(ok)
def dl(v):
    names = sorted({n for _, n in D}); ok = [n for n in names if D[v, n][0] == 'ok']
    med = lambda n: statistics.median(D[b, n][1] for b in ('base', 'base2', 'base3'))
    return sum(D[v, n][1] for n in ok) / sum(med(n) for n in ok), len(ok)
def owl(v):
    n = 0
    for l in open(f'res2/owl2.{v}.tsv'):
        f = l.split('\t'); n += f[0] in ('Approved', 'Extracredit') and f[7] in ('pass', 'erratum')
    return n
rows = [('indexed', 'Indexed model checker'), ('absorb', 'Absorption beyond atomic left sides'),
 ('incview', 'Incremental view'), ('scan', 'Scan memory'), ('tables', 'Per-query rule-finder tables'),
 ('split', 'ABox split'), ('refine', 'Pruning candidates with models'), ('anywhere', 'Anywhere blocking'),
 ('backjump', 'Backjumping'), ('early', r'Early $\exists$/$\forall$ clash'), ('sideorder', 'Order of disjuncts'),
 ('define', 'Definition recovery'), ('traversal', 'Classification traversal'), ('index', 'TBox index'),
 ('seen', 'Label set for satisfiable names'), ('intern', 'Short shared names'), ('hot', 'Conflict-directed splitting'),
 ('learn', 'Conflict learning'), ('told', 'Told subsumers'), ('unit', 'Disjunctions with a false side first'),
 ('sleep', 'Sleeping individuals'), ('labelset', 'Hashed label set in the checker'), ('relevant', 'Skipping irrelevant axioms'),
 ('apart', 'Difference table'), ('truein', r'$\exists$ met by propositional truth'), ('merge', 'Overlaying two models')]
CL = {'split', 'refine', 'traversal', 'seen', 'intern', 'told', 'merge'}
def cell(x, full): 
    r, k = x
    s = f'{r:.2f}' if r < 10 else f'{r:.0f}'
    return s + (f' ({k})' if k < full else '')
out = [f'none (all on) & 1.00 & 1.00 & {owl("base")}\\\\', r'\midrule']
for v, label in rows:
    d = '---' if v in ('define', 'intern', 'split') else cell(dl(v), 31)
    w = '---' if v in CL else str(owl(v))
    out.append(f'{label} & {cell(ore(v), 14)} & {d} & {w}\\\\')
pathlib.Path('rows.tex').write_text('\n'.join(out))
print('\n'.join(out))
