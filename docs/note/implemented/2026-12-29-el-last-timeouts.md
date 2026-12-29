# Local model checks for the last EL timeout and a large ABox

Status: implemented

Version: v0.61.1

## Problem

On ORE 2015, v0.61.0 stalled after preparation on ore_ont_3524. A class in this
materialized hierarchy has all 123,310 other named classes as superclasses. At the
corresponding node, every local inclusion could scan 123,311 labels twice.
On ore_ont_1579 the consistency check visited every row for each role inclusion
and built successor tables for each occurrence of a role in a chain.

## Decision

- Share `labSets` across the local checks. `labSets_mem` gives the atomic case of
  `holdsRowB_eq`. The class-to-node index still chooses the candidate nodes.
- Check each distinct edge role's forward and backward closures for all inclusions.
  Every positive relation has a witnessing edge. If its closure respects the
  inclusion, that edge also witnesses the consequent. If the test fails, the union
  may still satisfy the inclusion, so use the original check (`closedRoles_ok`).
- Index successors by role per node. The membership proof includes backward edges.
  `chainSucc_eq` and `exIndexed_eq` handle repeated successors and out-of-range
  endpoints. The role index replaces the backward-only filter for existentials.
- After nominal merging, emit an edge only if no earlier edge on that pair already
  contributes its role through the forward closure. This reduces the number of
  parallel edges fed to every index. The checker still validates the whole graph.
- Trace the number of nodes before evaluating the consistency check. The previous
  trace took the result as a strict argument and printed after the check.

## Alternatives

| Alternative | Why it lost |
|---|---|
| Tune EL saturation for 3524 | Stack samples showed repeated label membership tests in the checker. |
| Add a neighbor map for hubs | `hubMaps` already does that above degree 32. It leaves the full traversal per inclusion. |
| Filter the edge lists independently for every chain step | It still visits unrelated edges and repeats work for shared roles. |

## Consequences

The indexes use extra space. They do not change the graph semantics or the axioms of
the proofs. See [measurements](../../summary/2026-12-29-el-local-checks.md).
The original investigation brief is in commit `956f3dc`.

## Setup

- Build: `lake build daliowl` (cap memory, e.g. `systemd-run --user --scope -p MemoryMax=16G -p MemorySwapMax=0`).
- Corpus: `scripts/fetch-ore2015.sh` (data under `data/ore2015/pool_sample/files/`).
- Reference answers: `python3 -B scripts/ore.py reference --track el/classification --reasoner elk` writes `data/ore2015/results/elk/<name>.owl.tsv`
  (lines `sub`, `unsat`, `unknown`, tab separated).
- One run (stage lines on stderr with `DALI_ON=trace`):

```sh
O=ore_ont_3524
python3 -B -c "import sys,json; sys.path.insert(0,'scripts'); import ore; \
print(json.dumps(ore.task(ore.ROOT / 'files' / sys.argv[1])))" $O.owl > $O.json
DALI_ON=trace timeout 600 .lake/build/bin/daliowl < $O.json > $O.out 2> $O.err
```

- Compare on disk, not in Python sets (answers of large ontologies are GB; a script holding them in sets ran
  out of memory once and looked like a Dali failure):

```sh
for k in sub unsat unknown; do
  grep "^$k	" $O.out | LC_ALL=C sort -u > d.$k
  grep "^$k	" data/ore2015/results/elk/$O.owl.tsv | LC_ALL=C sort -u > r.$k
  echo "$k only-dali $(LC_ALL=C comm -23 d.$k r.$k | wc -l) only-ref $(LC_ALL=C comm -13 d.$k r.$k | wc -l)"
done
```

- Measure one big ontology at a time, 16 GB each; compare timings only between runs made side by side on
  the same machine.
