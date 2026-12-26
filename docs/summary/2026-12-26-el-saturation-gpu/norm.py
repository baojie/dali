"""EL normal form of a Dali classification task: one rule list over bit vectors.

Vectors 0..n-1 are the columns of the concept names (which contexts have A among their
subsumers), vectors n..n+m-1 the existential edges (which contexts X have X ⊑ ∃r.F).
A rule (dst, a, b, gv, gb) says: if gv < 0 or bit gb of vector gv is set, dst |= a (& b).
Nominals are read as names (they stand for individuals in assertions).
"""
import json, sys

def main(path, out):
    d = json.load(open(path))
    ids, subs, incl, chains = {"⊤": 0, "⊥": 1}, [], [], []
    def name(k):
        return ids.setdefault(k, len(ids))
    nf1, nf2, nf3, nf4, skipped, fresh = [], [], [], [], 0, [0]
    def pure(c):
        t = c[0]
        if t in ("atom", "nom", "top", "bot"):
            return True
        if t == "and":
            return pure(c[1]) and pure(c[2])
        return t == "ex" and pure(c[2])
    def atom(c):
        if c[0] in ("atom", "nom"):
            return name(c[0][0] + c[1])
        return {"top": 0, "bot": 1}[c[0]]
    lhsm, rhsm = {}, {}
    def lhs(c):  # a name that c is subsumed into
        if c[0] not in ("and", "ex"):
            return atom(c)
        key = json.dumps(c)
        if key not in lhsm:
            x = lhsm[key] = name("L" + key)
            if c[0] == "and":
                nf2.append((lhs(c[1]), lhs(c[2]), x))
            else:
                nf4.append((c[1], lhs(c[2]), x))
        return lhsm[key]
    def filler(c):  # a name subsumed by c
        if c[0] not in ("and", "ex"):
            return atom(c)
        key = json.dumps(c)
        if key not in rhsm:
            x = rhsm[key] = name("R" + key)
            rhs(x, c)
        return rhsm[key]
    def rhs(a, c):
        if c[0] == "and":
            rhs(a, c[1]); rhs(a, c[2])
        elif c[0] == "ex":
            nf3.append((a, c[1], filler(c[2])))
        else:
            nf1.append((a, atom(c)))
    for ax in d["premises"]:
        t = ax[0]
        if t == "sub" and pure(ax[1]) and pure(ax[2]):
            rhs(lhs(ax[1]), ax[2])
        elif t == "incl":
            incl.append((ax[1], ax[2]))
        elif t == "trans":
            chains.append((ax[1], ax[1], ax[1]))
        elif t == "chain" and len(ax[1]) == 2:
            chains.append((ax[1][0], ax[1][1], ax[2]))
        else:
            skipped += 1
    classify = [name("a" + a) for a in d["classify"]]
    n = len(ids)
    # role hierarchy, reflexive and transitive
    sup = {}
    def supers(r):
        if r not in sup:
            seen, todo = {r}, [r]
            while todo:
                x = todo.pop()
                for a, b in incl:
                    if a == x and b not in seen:
                        seen.add(b); todo.append(b)
            sup[r] = seen
        return sup[r]
    pairs, byrole = {}, {}
    def pair(r, f):
        if (r, f) not in pairs:
            pairs[(r, f)] = len(pairs)
            byrole.setdefault(r, []).append(f)
        return pairs[(r, f)]
    rules = []
    for a, r, f in nf3:
        rules.append((n + pair(r, f), a, -1, -1, 0))
    # pairs needed by role inclusions and chains
    todo = list(pairs)
    done = 0
    while done < len(pairs):
        todo = list(pairs)[done:]
        done = len(pairs)
        for r, f in todo:
            for s in supers(r):
                pair(s, f)
            for r1, r2, t in chains:
                if r == r2:          # (X,r1,Y),(Y,r2,f) => (X,t,f)
                    pair(t, f)
    for (r, f), k in pairs.items():
        for s in supers(r) - {r}:
            rules.append((n + pairs[(s, f)], n + k, -1, -1, 0))
        rules.append((1, n + k, -1, 1, f))     # an edge to an unsatisfiable filler
    for a, b in nf1:
        rules.append((b, a, -1, -1, 0))
    for a, b, c in nf2:
        rules.append((c, a, b, -1, 0))
    for r, a, c in nf4:
        for f in byrole.get(r, []):
            rules.append((c, n + pairs[(r, f)], -1, a, f))
    for r1, r2, t in chains:
        for z in byrole.get(r2, []):
            for y in byrole.get(r1, []):
                rules.append((n + pairs[(t, z)], n + pairs[(r1, y)], -1, n + pairs[(r2, z)], y))
    roles = {r: i for i, r in enumerate(sorted({r for r, _ in pairs} | {r for c in chains for r in c}
                                              | {x for p in incl for x in p} | {r for r, _, _ in nf4}))}
    with open(out, "w") as f:
        print(n, len(pairs), len(classify), len(rules), skipped, file=f)
        print(*classify, file=f)
        for x in rules:
            print(*x, file=f)
        # the same axioms for the sparse baseline
        print(len(nf1), len(nf2), len(nf3), len(nf4), len(incl), len(chains), len(roles), file=f)
        for a, b in nf1: print(a, b, file=f)
        for a, b, c in nf2: print(a, b, c, file=f)
        for a, r, b in nf3: print(a, roles[r], b, file=f)
        for r, a, c in nf4: print(roles[r], a, c, file=f)
        for r, s in incl: print(roles[r], roles[s], file=f)
        for c in chains: print(*(roles[r] for r in c), file=f)
    json.dump(ids, open(out + ".dump.ids", "w"))
    print(f"{path}: concepts={n} edges={len(pairs)} rules={len(rules)} classes={len(classify)} skipped={skipped}")

main(*sys.argv[1:])
