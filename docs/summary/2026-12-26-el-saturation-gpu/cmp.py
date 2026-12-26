"""Compare the saturation's named subsumptions with Dali's classification output, pair by pair."""
import json, sys
task, dump, out = sys.argv[1:]
names = json.load(open(task))["classify"]
# norm.py numbers names in order of first use; repeat its mapping for the classes
ids = json.load(open(dump + ".ids"))
back = {ids["a" + n]: n for n in names}
sat, unsat = set(), set()
for l in open(dump):
    f = l.split()
    if f[0] == "unsat": unsat.add(back[int(f[1])])
    else: sat.add((back[int(f[0])], back[int(f[1])]))
dali, du = set(), set()
for l in open(out):
    f = l.rstrip("\n").split("\t")
    if f[0] == "sub" and f[1] != f[2]: dali.add((f[1], f[2]))
    elif f[0] == "unsat": du.add(f[1])
    elif f[0] == "unknown": print("unknown", f[1])
print(f"sat={len(sat)} dali={len(dali)} only_sat={len(sat - dali)} only_dali={len(dali - sat)} unsat={len(unsat)}/{len(du)}")
