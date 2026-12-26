# Summary: parallel satisfiability tests with a persistent knowledge base

## Question and baseline

The first parallel experiment (batches of satisfiability tests on `Task.spawn`,
[`../2026-12-25-gpu-literature.md`](../2026-12-25-gpu-literature.md), section 8) was slower on 3 of 5
ontologies and used 4 to 12 times the CPU time. It was put down partly to atomic reference counts on
the shared objects. Does marking them persistent (`Runtime.markPersistent`) remove that cost
(idea 1 of [the survey](2026-12-26-parallel-survey.md)), and where does the time of classification go?

Baseline: v0.43.0, the same build with batch size 1. Lean 4.36, a shared 128-core server with 1 TB,
load average 6 to 11. Workload: the 14 profiled ORE 2015 tasks, one at a time, 150 s limit, memory cap
60 GB. One run per configuration.

## How to reproduce

Apply [`experiment.patch`](2026-12-26-parallel-sat/experiment.patch) (experiment only: it reads
`DALI_BATCH` and `DALI_PERSIST` from the environment and prints phase markers), build `daliowl`, copy it
to `daliowl.par` next to [`phases.py`](2026-12-26-parallel-sat/phases.py) and
[`run.sh`](2026-12-26-parallel-sat/run.sh), and run `bash run.sh <batch> <0|1> <tasks>`.
`LEAN_NUM_THREADS` is set to the batch size. The patch marks persistent the defined knowledge base,
the prepared tables and the pre-model; each task runs a test and the check of its model.

## Results

Wall time in seconds. `p1` is the satisfiability phase (including the check of each model), `p2` the
subsumption phase.

| Ontology | 1 thread: total | p1 | p2 | 8, persistent: total | p1 | 32, persistent: total | p1 | 8, not persistent: total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| el-8864 | 16.0 | 10.0 | 1.9 | 7.8 | 1.6 | 6.9 | 0.7 | 14.3 |
| dl-13762 | 14.6 | 1.8 | 12.7 | 14.9 | 1.9 | 15.0 | 1.9 | 47.6 |
| dl-6999 | 8.8 | 8.3 | 0.4 | 2.1 | 1.6 | 1.2 | 0.7 | 2.3 |
| el-15793 | 7.8 | 1.2 | 3.9 | 7.1 | 0.5 | 6.9 | 0.2 | 8.7 |
| el-2129 | 6.7 | 4.1 | 0.9 | 3.3 | 0.9 | 2.9 | 0.4 | 7.3 |
| el-9612 | 6.6 | 3.2 | 2.2 | 3.9 | 0.6 | 3.4 | 0.3 | 8.0 |
| dl-6817 | 6.2 | 0.0 | 0.0 | 6.1 | 0.0 | 6.2 | 0.0 | 6.2 |
| el-13578 | 5.8 | 5.6 | 0.0 | 3.8 | 3.7 | 2.4 | 2.3 | 33.7 |
| el-1493 | 3.7 | 1.7 | 1.3 | 2.4 | 0.4 | 2.2 | 0.2 | 4.4 |
| dl-15944 | 3.7 | 2.7 | 0.6 | 2.1 | 1.1 | 1.8 | 0.9 | 3.5 |
| el-3313 | 3.5 | 0.1 | 0.0 | 3.5 | 0.1 | 3.4 | 0.1 | 3.6 |
| dl-9772 | 1.7 | 0.9 | 0.5 | 1.4 | 0.6 | 1.2 | 0.3 | 1.8 |
| el-4655 | 1.6 | 0.8 | 0.4 | 1.0 | 0.2 | 0.9 | 0.1 | 1.8 |
| dl-8744 | 0.9 | 0.2 | 0.1 | 0.9 | 0.2 | 0.9 | 0.1 | 1.3 |

Sums over the 14 tasks:

| Threads | 1 | 4 | 8 | 16 | 32 | 8, not persistent |
|---|---:|---:|---:|---:|---:|---:|
| wall (s) | 87.6 | 65.2 | 60.3 | 57.3 | 55.3 | 144.5 |
| user CPU (s) | 87 | 99 | 111 | 128 | 136 | 579 |

- Persistent, 4 to 32 threads; all six configurations gave the same output on all 14 tasks (equal MD5).
- A first run of four configurations was thrown away: the patch had not compiled and the old binary ran.
- Time outside the two phases: the consistency check of the ABox takes 5.9 s of 6.2 s on dl-6817 and
  3.3 s of 3.5 s on el-3313; `KB.define` takes 3.1 s on el-8864 and 1.1 s on el-2129.
  (Corrected later the same day: `phases.py` names a span after the marker that opens it, and the first
  version of this file read `define=` and `parse=` as the step itself.)

## What it shows and does not

- With the shared objects persistent, the CPU cost of parallelism is small (1.3 times at 8 threads)
  and `p1` speeds up 3 times at 8 threads and 5 times at 32 (sum). Without, it costs 6.7 times the CPU
  and is slower than one thread.
- Most of the gain is in `p1`. The survey expected the subsumption phase to hold most of the tests;
  on these tasks it runs few (0 to 931) and is not where the time goes, except on dl-13762.
- Not measured: persistent with one thread; memory held because persistent objects are never freed
  (peak RSS changed little here); the full ORE run; repeated runs; the kernel proofs with this code.

## Next

1. To release it: a `jobs` parameter instead of environment variables, `markPersistent` (`unsafe`)
   behind `implemented_by`, the full ORE regression and `#print axioms`.
2. `KB.define` and the ABox consistency check are sequential and now among the largest costs.
3. The subsumption phase: little to gain on these tasks.
