#!/usr/bin/env python3
"""Plot user CPU time of the `daliowl` executable per version on the 14 profiling tasks.
Input: JSON {vs, ts, T, old} written by the measurement run (`old`: versions before 0.28, with
timeouts counted at the limit, so their sums are lower bounds); output: SVG or PNG."""
import json, sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

d = json.load(open(sys.argv[1]))
vs, ts, T, old = d["vs"], d["ts"], d["T"], d.get("old", {})
oldvs = sorted({k.split("|")[0] for k in old}, key=lambda v: [int(x) for x in v[1:].split(".")])
allv = oldvs + vs
def t(v, k): return old[f"{v}|{k}"]["t"] if v in oldvs else T[f"{v}|{k}"]
def to(v, k): return old[f"{v}|{k}"]["to"] if v in oldvs else False
lab = [v[1:-2] if v.endswith(".0") else v[1:] for v in allv]
tot = [sum(t(v, k) for k in ts) for v in allv]
nto = [sum(to(v, k) for k in ts) for v in allv]

fig, (a, b) = plt.subplots(1, 2, figsize=(17, 5.6), gridspec_kw={"width_ratios": [1, 1.25]})
for i, v in enumerate(allv):
    a.bar(i, tot[i], color="#2a6f97", hatch="//" if nto[i] else None, edgecolor="white" if nto[i] else None,
          alpha=0.55 if nto[i] else 1)
    a.text(i, tot[i] + 15, (f"≥{tot[i]:.0f}\n{nto[i]} t/o" if nto[i] else f"{tot[i]:.0f}"),
           ha="center", fontsize=6)
a.set_xticks(range(len(allv)), lab, rotation=60, fontsize=8)
a.set_ylabel("user CPU seconds, sum over 14 tasks")
a.set_ylim(0, max(tot) * 1.15)
a.set_title(f"Total: ≥{tot[0]:.0f} s to {tot[-1]:.0f} s (hatched: timeouts counted at 150 s)")
a.title.set_fontsize(9)
a.spines[["top", "right"]].set_visible(False)

cm = plt.get_cmap("tab20")
for k, name in enumerate(ts):
    y = [t(v, name) for v in allv]
    b.plot(range(len(allv)), y, lw=1.2, color=cm(k % 20), label=name)
    b.plot([i for i, v in enumerate(allv) if to(v, name)], [150] * sum(to(v, name) for v in allv),
           "x", color=cm(k % 20), ms=6)
b.axhline(150, color="gray", lw=0.6, ls=":")
b.set_yscale("log")
b.set_xticks(range(len(allv)), lab, rotation=60, fontsize=8)
b.set_ylabel("user CPU seconds (log); x = timeout at 150 s")
b.set_title("Per task (ORE 2015 classification)", fontsize=9)
b.legend(ncol=2, fontsize=7, frameon=False, loc="lower left")
b.spines[["top", "right"]].set_visible(False)
fig.suptitle("Dali Reasoner: same machine, same 14 ORE 2015 tasks; every finished run gives the same answer in every version", fontsize=10)
fig.tight_layout()
fig.savefig(sys.argv[2], format=sys.argv[2].rsplit(".", 1)[1])
