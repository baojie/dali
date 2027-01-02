---
created: 2027-01-02 02:49 -0800
issue: 2569
context: ORE 9835
---

# Count generated facts against the saturation budget

Status: implemented

Version: v0.71.1

The EL saturation loop keeps two append-only arrays, one for label
facts and one for edges. The two cursors advance by one in total per
processing iteration, even for a fact that is skipped. Success requires
one further iteration to discover that both cursors are at the end.

With total fuel F and cumulative lengths s and e, completion therefore
requires s + e + 1 ≤ F. Once s + e ≥ F, return the existing failure
result immediately. Do not compare cumulative lengths with *remaining*
fuel, which would count processed entries twice. A three-fact regression
checks failure at fuel three and success at four.

This change affects only proposal generation. The original loop could
not return a graph after the guard fires. No partial graph, proof or
logical verdict is produced. A single iteration can still enqueue many
edges, so this is no general memory bound. See the [trace and comparison](../../summary/2027-01-02-saturation-budget.md).
