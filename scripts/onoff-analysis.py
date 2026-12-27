"""Summarize scripts/onoff-run.sh: what an optimization is worth, by feature of the ontology.

  python3 -B scripts/onoff-analysis.py WORKDIR

Reads WORKDIR/onoff/*.res (and onoff150/*.res, a rerun of the tasks that hit the first limit, in the form
`NAME on off md5on md5off`) and WORKDIR/prof/*.prof (the line printed with `DALI_ON=profile-only`).
"""
import glob, os, re, statistics as st, sys

EMPTY = "d41d8cd9"  # checksum of an empty output: the run did not finish


def read(work):
    prof = {}
    for f in glob.glob(work + "/prof/*.prof"):
        prof[os.path.basename(f)[:-5]] = {k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", open(f).read())}
    rows = []
    for f in glob.glob(work + "/onoff/*.res"):
        t = os.path.basename(f)[:-4]
        x = open(f).read().split()
        on, off = min(float(x[1]), float(x[2])), min(float(x[3]), float(x[4]))
        ho, hf = x[5], x[6]
        f2 = work + "/onoff150/" + t + ".res"
        if os.path.exists(f2):
            y = open(f2).read().split()
            if "." not in y[1]:             # no time line: the run was killed
                on = off = None; ho = EMPTY; hf = None
            else:
                on, ho = float(y[1]), y[3]
                off, hf = (None, None) if y[2] == "NA" else (float(y[2]), y[4])
        if ho == EMPTY: on = None
        if hf == EMPTY: off = None
        rows.append(dict(t=t, on=on, off=off, ho=ho, hf=hf, **prof.get(t, {})))
    return rows


def main(work):
    rows = read(work)
    fin = [r for r in rows if r["on"] is not None and r["off"] is not None]
    print("tasks", len(rows), "| both finished", len(fin),
          "| different output among them:", [r["t"] for r in fin if r["ho"] != r["hf"]])
    big = [r for r in fin if max(r["on"], r["off"]) >= 1.0]
    son, soff = sum(r["on"] for r in big), sum(r["off"] for r in big)
    print(f"both finished, 1 s or more: {len(big)} tasks, on {son:.0f} s, off {soff:.0f} s, ratio {son / soff:.2f}")

    def group(name, pred):
        g = [r for r in big if pred(r)]
        if g:
            print(f"{name:34} n={len(g):3} median {st.median(r['on'] / r['off'] for r in g):.2f}"
                  f"  sum ratio {sum(r['on'] for r in g) / sum(r['off'] for r in g):.2f}")
    group("EL", lambda r: r["el"] == 1); group("not EL", lambda r: r["el"] == 0)
    group("left sides that are names >= 90%", lambda r: r["atomLhs"] >= 0.9 * r["gcis"])
    group("left sides that are names < 50%", lambda r: r["atomLhs"] < 0.5 * r["gcis"])
    group("left sides that are nominals > 50%", lambda r: r["nomLhs"] > 0.5 * r["gcis"])
    group("inclusions < 5000", lambda r: r["gcis"] < 5000)
    group("5000 <= inclusions < 30000", lambda r: 5000 <= r["gcis"] < 30000)
    group("inclusions >= 30000", lambda r: r["gcis"] >= 30000)
    group("number restrictions", lambda r: r["card"] == 1); group("disjunction", lambda r: r["or"] == 1)
    rule = lambda r: r["atomLhs"] >= 0.5 * r["gcis"] and r["gcis"] >= 3000
    print(f"sum: always on {son:.0f} | always off {soff:.0f} | by a rule on the features "
          f"{sum(r['on'] if rule(r) else r['off'] for r in big):.0f} | best of both per task "
          f"{sum(min(r['on'], r['off']) for r in big):.0f}")
    slow = sorted((r for r in big if r["on"] > 1.05 * r["off"]), key=lambda r: -r["on"] / r["off"])
    print(f"slower with the optimization by more than 5%: {len(slow)} tasks")
    for r in slow[:8]:
        print(f"  {r['t']:14} on {r['on']:6.1f} off {r['off']:6.1f}  inclusions {r['gcis']}")


main(sys.argv[1])
