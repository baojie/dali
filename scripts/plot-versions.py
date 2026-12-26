#!/usr/bin/env python3
"""Plot user CPU time of the `daliowl` executable per version on the 14 profiling tasks.
Input: JSON {vs, ts, T} written by the measurement run; output: SVG."""
import json, sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

d = json.load(open(sys.argv[1]))
vs, ts, T = d["vs"], d["ts"], d["T"]
lab = [v[1:].replace(".0", "") if v.endswith(".0") else v[1:] for v in vs]
tot = [sum(T[f"{v}|{t}"] for t in ts) for v in vs]

fig, (a, b) = plt.subplots(1, 2, figsize=(13, 5), gridspec_kw={"width_ratios": [1, 1.25]})
bars = a.bar(range(len(vs)), tot, color="#2a6f97")
for i, x in enumerate(tot):
    a.text(i, x + 8, f"{x:.0f}", ha="center", fontsize=8)
a.set_xticks(range(len(vs)), lab, rotation=60, fontsize=8)
a.set_ylabel("user CPU seconds, sum over 14 tasks")
a.set_title(f"Total: {tot[0]:.0f} s to {tot[-1]:.0f} s ({tot[0] / tot[-1]:.1f}x)")
a.spines[["top", "right"]].set_visible(False)

cm = plt.get_cmap("tab20")
for k, t in enumerate(ts):
    y = [T[f"{v}|{t}"] for v in vs]
    b.plot(range(len(vs)), y, marker="o", ms=3, lw=1.2, color=cm(k % 20), label=t)
b.set_yscale("log")
b.set_xticks(range(len(vs)), lab, rotation=60, fontsize=8)
b.set_ylabel("user CPU seconds (log scale)")
b.set_title("Per task (ORE 2015 classification)")
b.legend(ncol=2, fontsize=7, frameon=False, loc="upper right")
b.spines[["top", "right"]].set_visible(False)
fig.suptitle("Dali Reasoner: same machine, same 14 ORE 2015 tasks, answers identical in every version", fontsize=10)
fig.tight_layout()
fig.savefig(sys.argv[2], format=sys.argv[2].rsplit(".", 1)[1])
