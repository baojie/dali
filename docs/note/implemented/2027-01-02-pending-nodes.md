---
created: 2027-01-02 03:30 -0800
issue: 2569
context: ORE 7237 and 7532
---

# Ordered pending nodes for the memoized finder

Status: implemented

Version: v0.73.0

A skip bit still costs a visit on every scan. Keep pending awake nodes
in ordered sets per rule, removing a node only after finding no action.
On a local change reinsert it and the neighbors whose rules can read
that change. For example a new universal can enable propagation across
old edges, and a new ordinary label can enable a neighbor's upper bound.
Index domains by edge direction while retaining rule order.

Only rechecking the endpoints of a new edge misses two-edge paths.
Include adjacent starts and invalidate all starts for longer chains or
old nodes changing visibility. A forced merge prepends copies, retires
one node and may wake the survivor. Update the view and affected sets.
A branching merge may add inequality instead, so rebuild on that action.
Waking the whole graph also rebuilds. The kernel path still uses lists.

The [trial](../../summary/2027-01-02-pending-nodes.md) shows why changing
the queue alone was insufficient. The checker is unchanged.
