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

# Two panels stacked, on a narrow canvas: a page shows the figure about 830 px wide, so the canvas
# must not be much wider than that or the text becomes unreadable.
plt.rcParams.update({"font.size": 10})
fig, (a, b) = plt.subplots(2, 1, figsize=(9, 11.5), gridspec_kw={"height_ratios": [1, 1.35]})
x = range(len(allv))
for i, v in enumerate(allv):
    a.bar(i, tot[i], color="#2a6f97", hatch="//" if nto[i] else None, edgecolor="white" if nto[i] else None,
          alpha=0.55 if nto[i] else 1)
    a.text(i, tot[i] + 25, f"≥{tot[i]:.0f}" if nto[i] else f"{tot[i]:.0f}", ha="center", va="bottom",
           rotation=90, fontsize=8.5)
a.set_xticks(x, lab, rotation=90, fontsize=9)
a.set_xlim(-0.7, len(allv) - 0.3)
a.set_ylabel("user CPU seconds, sum of 14 tasks")
a.set_ylim(0, max(tot) * 1.2)
a.set_title(f"Total: ≥{tot[0]:.0f} s (v{lab[0]}) to {tot[-1]:.0f} s (v{lab[-1]}). "
            "Hatched: timeouts counted at 150 s", fontsize=10.5)
a.spines[["top", "right"]].set_visible(False)

cm = plt.get_cmap("tab20")
for k, name in enumerate(ts):
    y = [t(v, name) for v in allv]
    b.plot(x, y, lw=1.5, color=cm(k % 20), label=name)
    b.plot([i for i, v in enumerate(allv) if to(v, name)], [150] * sum(to(v, name) for v in allv),
           "x", color=cm(k % 20), ms=7)
b.axhline(150, color="gray", lw=0.7, ls=":")
b.set_yscale("log")
b.set_xticks(x, lab, rotation=90, fontsize=9)
b.set_xlim(-0.7, len(allv) - 0.3)
b.set_ylabel("user CPU seconds (log); × = timeout at 150 s")
b.set_title("Each of the 14 ORE 2015 classification tasks", fontsize=10.5)
b.legend(ncol=5, fontsize=9, frameon=False, loc="upper center", bbox_to_anchor=(0.5, -0.11))
b.spines[["top", "right"]].set_visible(False)
fig.suptitle("Dali Reasoner speed by version (same machine, same tasks, same answers)", fontsize=12)
fig.tight_layout()
fig.savefig(sys.argv[2], format=sys.argv[2].rsplit(".", 1)[1])
