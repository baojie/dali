# Count the non-Horn concept inclusions of ORE ontologies (roadmap L7): python3 scripts/ore-horn.py names.txt out.tsv jobs
import sys, json, collections
from multiprocessing import Pool
sys.path.insert(0, "scripts")
import ore

def fill(c): return c[3] if len(c) > 3 else ["top"]

def L(c):
    t = c[0]
    if t in ("top", "bot", "atom", "nom", "data", "self"): return True
    if t in ("and", "or"): return all(L(x) for x in c[1:])
    if t == "ex": return L(c[2])
    if t == "min": return L(fill(c))
    return False  # neg, all, max on the left

def disj(c):
    return [y for x in c[1:] for y in disj(x)] if c[0] == "or" else [c]

def R(c, why):
    t = c[0]
    if t in ("top", "bot", "atom", "nom", "data", "self"): return True
    if t == "and": return all(R(x, why) for x in c[1:])
    if t in ("all", "ex"): return R(c[2], why)
    if t == "min": return R(fill(c), why)
    if t == "max":
        if c[1] <= 1 and L(fill(c)): return True
        why.append("max>=2" if c[1] > 1 else "max-nonhorn-filler"); return False
    if t == "neg":
        if L(c[1]): return True
        why.append("neg-nonhorn"); return False
    if t == "or":
        ds = disj(c); pos = [d for d in ds if not (d[0] == "neg" and L(d[1])) and d[0] != "bot"]
        if len(pos) <= 1: return all(R(d, why) for d in pos)
        why.append("or"); return False
    why.append(t); return False

def one(name):
    try:
        t = ore.task(ore.ROOT / "files" / name)
    except Exception as e:
        return (name, -1, -1, {"error": str(e)[:60]})
    n = 0; kinds = collections.Counter(); subs = 0
    for p in t["premises"]:
        if p[0] != "sub" or len(p) < 3 or not isinstance(p[1], list) or not isinstance(p[2], list): continue
        subs += 1; why = []
        if not L(p[1]): why.append("left-" + p[1][0] if p[1][0] in ("neg","all","max") else "left")
        if not R(p[2], why) or why:
            n += 1; kinds.update(set(why))
    return (name, len(t["premises"]), n, dict(kinds))

if __name__ == "__main__":
    names = [l.strip() for l in open(sys.argv[1]) if l.strip()]
    with Pool(int(sys.argv[3])) as p, open(sys.argv[2], "w") as out:
        for r in p.imap_unordered(one, names):
            out.write("%s\t%d\t%d\t%s\n" % (r[0], r[1], r[2], json.dumps(r[3]))); out.flush()
    open(sys.argv[2] + ".done", "w").write("ok\n")
