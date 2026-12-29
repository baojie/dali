# Checking wide labels and role hierarchies (v0.61.1)

## Question and method

Can the last of the 52 EL timeouts finish in 180 seconds, and where does the
consistency check on the large ABox spend its time? Compare v0.61.0 (67e57fb)
and v0.61.1 on one shared 32-thread workstation. The intervening commit 956f3dc
only adds the brief. The host was under substantial and variable load. These are
wall times for the worker, including JSON input and output, excluding conversion
from OWL. Each large worker had 16 GB, no swap, and a 180 s deadline.

See the [note](../note/implemented/2026-12-29-el-last-timeouts.md) for the input
and disk comparison commands. Generate ELK references with `scripts/ore.py reference
--track el/classification --reasoner elk` (the two file names alone suffice).
Use `DALI_ON=trace`, timestamp stderr and sample the worker thread with GDB.
The earlier consistency trace printed after the check. The new one prints before
it, so the interval to `prepared` also includes TBox extraction and preparation.

## Two large EL inputs

| ORE ID | v0.61.0 with sampling | v0.61.1 | Unique sub pairs | Unsat | Unknown |
|---|---:|---:|---:|---:|---:|
| 3524 | timeout | 110.464 s | 1,604,386 | 0 | 0 |
| 1579 | completed | 40.056 s | 56,782 | 0 | 0 |

All three sorted comparisons with ELK were empty in both directions for both
ontologies. The baseline output for 1579 also agreed. The result on 3524 completes
the set of 52 across rounds. Only these two large inputs were rerun here.

- 3524: 24 samples in `holdsRowB` under `inclLocal` on the baseline. The wide node
  turned repeated linear label membership tests into quadratic work. With label
  sets, preparation ended at 31.787 s, the checked model was available at 38.847 s
  and the certificate at 69.082 s. Zero subsumption searches.
- 1579: stacks included `exRowB` and `allNear` under `indexedCheckW`. The original
  neighbor lookup already uses a hash map above degree 32. The repeated work
  includes a traversal per role inclusion and successor construction per chain
  step. Checking closures alone left a 76 s run, and filtering each chain step
  directly still took 71 s in another run. With the role index, two intervals
  from model construction completion to TBox preparation were 9.99 and 9.47 s.
  Omitting covered edges after nominal merging gave 6.34 and 6.03 s. In the last
  run the model was ready at 31.398 s and the TBox at 37.431 s. Model construction
  remains expensive. Load and sampling preclude a precise speedup estimate.

## Regression checks

Build `daliowl` and `dalitest`, run `.lake/build/bin/dalitest`, `scripts/stage1.sh`
and `PYTHONPATH=scripts python3 -B -m unittest discover -s tests`.
Random counts remained 2691/309/0, 2698/302/0, 2793/200/7 and 2518/464/18.
SHOQ gave 2610/390 with zero disagreements. KRSS passed 5, DIG passed 45 with
zero wrong, 3 unknown and 1 unsupported. The nine theorem audit from v0.47.0
plus `checkLocal_sound`, `closedRoles_ok`, `mem_roleRows`, `exIndexed_eq` and
`chainSucc_eq` reported only propext, Classical.choice and Quot.sound.
All 76 Python unit tests passed.

## ORE through 10,000 logical axioms

Run each build with `python3 -B scripts/ore.py run --track el/classification
--reference elk --max-axioms 10000 --jobs 5 --timeout 180 --memory 3G`, then
use `dl/classification` and HermiT for DL. Compare by ontology name.
The two builds ran on the same machine, one batch per version and track.

| Track (165 each) | v0.61.0 pass / timeout | v0.61.1 pass / timeout | Other results in each |
|---|---:|---:|---|
| EL | 164 / 1 | 163 / 2 | none |
| DL | 129 / 31 | 130 / 30 | 4 unsupported, 1 partial |

Zero wrong answers. Four statuses changed. The paired rerun started both
versions together on the affected inputs, with a 180 s deadline. Times are
seconds, in baseline / candidate order. A dash means timeout.

| ID | Batch | Paired rerun |
|---|---:|---:|
| EL 13621 | 162.921 / — | 176.695 / — |
| DL 14194 | 176.386 / — | 166.867 / 167.804 |
| DL 541 | — / 160.654 | — / — |
| DL 7775 | — / 137.556 | — / — |

For ore_ont_13621, run the workers separately with the same preconverted
JSON, candidate first, timing each worker with GNU time. Both passed with
19,296 subsumptions identical to ELK and no unsatisfiable or unknown names.
Wall time was 169.09 / 169.79 s. User CPU was 117.79 / 127.98 s, an increase
of 8.7% whose cause has not been investigated. We count this as a deadline
case and no loss of coverage. The batch timeout is reproducible under load.
The two apparent DL gains also depend on timing. No speedup is claimed for
the small tracks.
