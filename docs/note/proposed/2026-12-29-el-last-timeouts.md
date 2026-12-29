# The last EL timeout and a slow EL consistency check

status: proposed
date: 2026-12-29
context: roadmap §3.6 L7 (`docs/2026-12-24-roadmap.md`); after v0.60.0, 51 of the 52 EL timeouts of the full
track classify (`docs/summary/2026-12-28-el-certificates-and-nominals.md`). This note is the brief for whoever
takes the two items below.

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

## 1. ore_ont_3524 stops after "prepared"

1,974,320 inclusions, 123,311 names, no definitions, no assertions known to matter. Trace with v0.60.0
(seconds since start):

```
   1.89 trace: input 337445129 bytes
   5.14 trace: read: JSON parsed
   5.33 trace: read: 1974320 inclusions
   5.82 trace: read: 123311 names interned
   7.33 trace: define: 0 definitions, 1974320 inclusions
   8.59 trace: prepared: 123313 names, 1974320 inclusions, 0 definitions
```

Nothing more within 180 s. The next line would be `EL model: ...` (`Dali/Classify.lean`, `classifyCore`), so
the time goes into `EL.model?` (normalize, saturate, building the graph) or into `Graph.checkLocal` of that
graph; it has not been split further. Steps:

1. Add trace lines inside `EL.model?` (after `normalize`, after `saturate`, after the graph) and before
   `Graph.checkLocal`, or attach gdb to a running process and sample stacks every few seconds.
2. Look for the pattern behind the last four EL fixes (v0.58.1 to v0.60.0): a linear step made quadratic by
   a list lookup (`List` index, `List.lookup`, `eraseDups`), or by copy-on-write of a shared `HashSet` or
   `HashMap` (see `EL.addTo`).
3. Fix, keeping the shape of the repository: the search may be unproved, the checker stays proved.

Done when: ore_ont_3524 classifies within 180 s at 16 GB, its `sub`/`unsat` equal ELK's by the comparison
above, and the regression baselines are unchanged (`lake build dalitest`, then `.lake/build/bin/dalitest`:
2691/309/0, 2698/302/0, 2793/200/7, 2518/464/18; SHOQ 2610/390, disagree 0; dig 45/0/3/1; unit tests 76;
`#print axioms` on the 9 main theorems shows only `propext`, `Classical.choice`, `Quot.sound`). If it cannot be
made to finish, a summary in `docs/summary/` saying where the time goes is also a result.

## 2. ore_ont_1579: 54 s of a 67 s run in the consistency check

325,882 inclusions, 152,510 names, 66,423 `SameIndividual` axioms. It classifies since v0.60.0 (nominal
merging), in 67 s, but about 54 s of that is the check of the EL model (`Graph.checkLocal`, `Dali/Local.lean`).
Earlier profiling put the time in the role-inclusion part: `allNear` and `relatedIn` (`Dali/Graph.lean`, reached through
`indexedCheckW`; `checkOn` is in `Dali/Index.lean`), on nodes of very high degree (merged individuals get many edges).

To find out:

1. Confirm with gdb samples or a trace line around the role-inclusion check which function holds the time.
2. Check whether `allNear`/`relatedIn` walk the edge list of a node once per edge (quadratic in the degree);
   an index of edges by role, built once per node, may make it linear. The proof of `checkLocal_sound`
   must carry over (the csimp pattern of v0.58.1, `assertsFast` proved equal to `assertsRef`, is one way).

Done when: the check of 1579 takes a few seconds, same answers, same baselines as above; ORE 2015 up to
10,000 axioms (`scripts/ore.py`) shows no loss beside v0.61.0 run side by side.

## Rules that apply

Lean core only (no Mathlib, `sorry`, `native_decide`); English; a fix bumps the patch version, with
`lakefile.toml`, READMEs, CHANGELOG and `docs/design.md` together; a note in `docs/note/` and a summary in
`docs/summary/` per round. See `CLAUDE.md`.
