# Summary: hash indexes for `KB.define`

## Question and baseline

`KB.define` turns pairs of inclusions into definitions. It takes 3.1 s on el-8864 and 1.3 s on
el-2129, sequentially, before any test. Is that the algorithm, and can it be removed without weakening
the theorem?

Baseline: commit f2ea213 (v0.43.0 plus documents). Lean 4.36, a shared 128-CPU virtual machine.
Workload: the 14 profiled ORE 2015 tasks.

## How to reproduce

Build `daliowl` at both commits, run the 14 tasks and compare the output. For the time of `define`
alone, add `dbgTrace` markers before and after the call in `OwlBench.lean` and timestamp stderr.

## Results

Three passes were quadratic: `choose` (1.42 s on el-8864), the `covered` filter (1.08 s) and the filter
of implied GCIs (0.51 s), each scanning all GCIs or definitions once per candidate.

Change (`Dali/Define.lean`): `choose` is unproved, so a hash version is `implemented_by`; the two
filters are one function `split`, proved equal to an indexed version (`split_eq_fast`, `@[csimp]`).
The kernel still sees the list versions.

| `KB.define` (median of 5) | before | after |
|---|---:|---:|
| el-8864 | 3.04 s | 0.01 s |
| el-2129 | 1.31 s | 0.01 s |

- Output equal on all 14 tasks; `dalitest`, `dalidefinetest` and the demo print the same as before.
- `#print axioms` on `KB.define_models` and `split_eq_fast`: `propext`, `Classical.choice`, `Quot.sound`.
- Whole-run times are not reported: the machine's load rose to 89 during the measurement.

Differential run before release: every ORE 2015 EL and DL ontology of up to 10,000 axioms, 180 s,
3 in parallel, v0.45.0 against v0.45.0 plus this change (and, in an earlier round, v0.44.0 against v0.44.0
plus it). 286 ontologies classified by both, all output byte-equal; 39 time out in both; one (ore_ont_10908,
179.85 s against the 180 s limit) on one side only. Seconds on the compared ontologies: 1,370 before,
1,361 after.

## What it shows and does not

The pass was quadratic for no reason of the logic. Not measured: ontologies above 10,000 axioms beyond the two
larger profiled ones, and the DL'98, Pellet and W3C suites. The cycle test of `choose` still walks the definitions once
per candidate, which is quadratic for one long chain of definitions.

## Next

Released as v0.46.0. Next the other sequential cost found on the way: the
consistency check of the ABox (5.9 s on dl-6817, 3.3 s on el-3313), one search before classification.
