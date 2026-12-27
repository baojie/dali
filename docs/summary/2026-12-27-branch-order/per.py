"""One slow test at a time with 25 seeded branch orders; groups off to expose single tests."""
import collections, sys
from concurrent.futures import ThreadPoolExecutor
exec(open("trace.py").read().split("def traced")[0])

def singles(n):
    """run without groups and return the tests that took over 20 s (the last one may be unfinished)"""
    rc, secs, lines = run(n, {"DALI_TRACE": "1", "DALI_NOGROUP": "1"})
    t = [(a, l) for a, l in lines if l.startswith("T ")]
    out = [(b - a, l) for (a, l), b in zip(t, [a for a, _ in t[1:]] + [secs]) if l.startswith(("T sat", "T sub")) and b - a > 20]
    return n, sorted(out, reverse=True)[:2]

cases = [("ore_ont_1016.owl", "sat\tn3173"), ("ore_ont_2313.owl", "sat\tTOP"), ("ore_ont_9540.owl", "sat\tTOP"),
         ("ore_ont_6198.owl", "sub\tn6569\tn6571"), ("ore_ont_6198.owl", "sub\tn6521\tn6473"), ("ore_ont_6198.owl", "sub\tn6466\tn6468")]
with ThreadPoolExecutor(8) as pool:
    for n, ts in pool.map(singles, [f"ore_ont_{x}.owl" for x in "1603 3231 13444 11623 7052 7775 10908".split()]):
        print("singles", n, [(round(d), l) for d, l in ts], flush=True)
        for _, l in ts:
            cases.append((n, l[2:]))

def one(job):
    (n, test), seed = job
    rc, secs, lines = run(n, {"DALI_ONLY": test, "DALI_SEED": str(seed), "DALI_NOGROUP": "1"}, 300)
    ans = next((l.split()[-1] for _, l in lines if l.startswith("T only")), "none")
    return n, test.replace("\t", " "), seed, rc, round(secs, 1), ans

with ThreadPoolExecutor(32) as pool:
    res = list(pool.map(one, [(c, s) for s in range(25) for c in cases]))
by = collections.defaultdict(list)
for r in res:
    by[r[0], r[1]].append(r)
for k, rs in by.items():
    done = [r for r in rs if r[3] == 0]
    s0 = next(r for r in rs if r[2] == 0)
    print(*k, f"seed0 rc={s0[3]} {s0[4]}s {s0[5]}", f"finished {len(done)}/25",
          "secs", sorted(r[4] for r in done)[:6], collections.Counter(r[5] for r in done), sep="\t", flush=True)
print("ALLDONE")
