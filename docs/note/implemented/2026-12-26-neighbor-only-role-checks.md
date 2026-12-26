---
created: 2026-12-26 09:00 -0800
author: baojie
issue: -
context: steady-state profile of ore_ont_960 (SWEET), 6,586 s with v0.44.0
---

# Note: role checks over neighbors, memoized role closures, a value table

Status: implemented

Version: v0.47.0

## Problem

A profile of ore_ont_960 at the start of the run was misleading: it showed the consistency check and
the pre-model. Attached after ten minutes, when only classification tests run, it showed
`Graph.related` at 55 % of the time (35 % in the function itself):

- `transStep` (closing a model under transitive roles before it is checked; unverified, the checker
  vouches for the result) tested every triple of nodes, |trans| · n³;
- the checker's test of inverse roles (`checkInv` in `indexedCheckW`) tested every pair of nodes for
  each of the 13 inverse pairs.

After both were restricted to neighbors, two more costs appeared: the role closure `upF`/`upB`
(`roleClo` with 400 role inclusions) was recomputed for every edge every time adjacency rows were built,
and the extension of a data atom looked up the value of every node in the list of values.

## Decision

1. `transStep` on a large graph (30 nodes or more) visits, for each node, only the nodes of its
   adjacency row, and for each of them only their row. Related nodes are always in the row
   (`related_mem`), so the same edges are added. The neighbor lists are built once per step, sorted
   and without duplicates: a first version called `eraseDups` on the row at every visit, quadratic in
   the degree, and made ore_ont_10742 30 % slower (177 s to 229 s).
2. The inverse-role test in `indexedCheckW` uses `allNear` like the inclusion test. `allNear_eq_mem`
   states `allNear` for a test that can fail only at nodes of the row, and `related_adj_mem` shows that
   an edge in either direction puts the node in the row, so `indexedCheckW_eq` still holds.
3. `adjacencyFast` takes the closures from `upMemo`, a hash map from each role on an edge to its
   closure, computed once per build. `upMemo_get` shows every entry is the closure of its key, and
   `@[csimp] adjacency_eq_fast` swaps it in for compiled code.
4. `extensionW` reads data values from `valTable`; `valTableFast` builds it from a hash map
   (`vals_foldr_get`, `@[csimp] valTable_eq_fast`).

The kernel keeps the plain definitions everywhere; the proved equations carry the soundness over.

## Alternatives

| Option | Why not |
|---|---|
| Cache `roleUp` per role in `RBox` preparation | Changes the type that every proof about `RBox` uses; the memo per adjacency build is enough |
| Keep `transStep` on all triples and run it less often | It runs once per model; the cost is the cubic loop, not the number of calls |
| Deduplicate the row with `eraseDups` at each visit | Quadratic in the degree and repeated for every pair of nodes: ore_ont_10742 30 % slower |
| A neighbor index for `checkInv` separate from the rows | The adjacency rows already list the neighbors; `allNear` was proved for inclusions |
| Pass values as a parameter of `extensionW` like the label sets | Touches every caller; a local table per data atom keeps the signature |

## Consequences

- ore_ont_960 alone (under load 116): 6,586 s (v0.44.0, load 44) to 3,085 s, the same statistics. It is
  still far from 300 s. On a 128-core server at low load: 4,150 s (v0.44.0) to 1,214 s, byte-equal output.
- ore_ont_10742 (EL, transitive roles, nodes of high degree): 177 s to 151 s with the lists built once.
- On ontologies without inverse or transitive roles nothing changes (instructions −0.5 % to −1.7 %,
  identical outputs on 2453, 1481 and 10908).

## Sources

- `perf record --call-graph fp` attached to a running process after the start-up phase.
