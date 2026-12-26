# Summary: why the parallel satisfiability phase did not scale linearly

## Question and baseline

In [`2026-12-26-parallel-sat.md`](2026-12-26-parallel-sat.md) the satisfiability phase (`p1`) got 3
times faster on 8 threads and 5 times on 32, and the whole run 1.6 times. Where does the rest go?

Baseline: that experiment (v0.43.0 with persistent shared objects), Lean 4.36. Machine: a VMware guest
with 128 virtual CPUs on AMD EPYC, 2 NUMA nodes, shared, load average 6 to 9. Workload: the 14
profiled ORE 2015 tasks, per-task measurements on 6 of them. One run per configuration.

## How to reproduce

Build `daliowl` with one of the patches and run the script from the same directory
([`2026-12-26-parallel-scaling/`](2026-12-26-parallel-scaling/)): `timing.patch` gives `daliowl.bd` for
`breakdown.py <threads> <tasks>` and `sim.py <tasks>`; `window.patch` gives `daliowl.win`, timed with
`phases.py` of the previous experiment (`DALI_BATCH`, `DALI_WINDOW`, `DALI_PERSIST=1`); `procs.py` runs
the unpatched-scheduler binary `daliowl.par` as independent processes.

## Results

**1. Most of the run is still sequential.** With one thread the 14 tasks take 87.6 s, of which `p1` is
40.6 s. The other 54% bounds the whole run at 1.9 times, however many threads. It is mainly the
subsumption phase (about 25 s, half of it dl-13762), the ABox consistency check (9 s, dl-6817 and
el-3313) and `KB.define` (4 s, el-8864 and el-2129). (Corrected later the same day; an earlier version
attributed the consistency check to `define`, and `define` to parsing.)

**2. The batch barrier.** A batch ends when its slowest task ends, and `p1` was almost exactly the sum
of the longest task of each batch. Task times are very uneven on el-13578: median 0.7 ms, longest
443 ms, 28 tasks hold 44% of the time. Replacing the batches by a sliding window of `4 × threads`
names in flight:

| `p1` (s) | 1 thread | 8, batches | 8, window | 32, batches | 32, window |
|---|---:|---:|---:|---:|---:|
| el-13578 | 5.6 | 3.7 | 1.8 | 2.3 | 1.0 |
| el-8864 | 9.9 | 1.6 | 1.4 | 0.7 | 0.4 |
| dl-6999 | 8.4 | 1.6 | 1.6 | 0.7 | 0.6 |
| el-9612 | 3.1 | 0.6 | 0.4 | 0.3 | 0.2 |
| el-2129 | 4.1 | 0.9 | 0.6 | 0.4 | 0.2 |
| el-1493 | 1.7 | 0.4 | 0.3 | 0.2 | 0.2 |
| sum | 32.8 | 8.8 | 6.1 | 4.6 | 2.6 |

Speed-up of `p1` on these six: 3.7 to 5.4 times on 8 threads, 7 to 13 times on 32. Whole run of the six:
47.1 s, 20.3 s (8), 16.7 s (32). Output equal to the sequential one in all runs; the numbers of tests
and cache hits are the same.

**3. A task is slower next to other threads.** Summed task time grows with the threads: el-13578 5.6 s
(1), 6.8 s (8), 8.3 s (32); el-8864 9.9, 11.6, 13.6; dl-6999 8.4, 11.2, 13.2. Independent
single-threaded processes on the same tasks do not slow down at 8 (within 1%) and by 8 to 9% at 32
(median). So the machine's capacity explains little of it at 8 threads; something shared inside one
process does. The cause was not identified.

**4. Small costs.** Names that an earlier model of the same batch would have made known are tested
anyway: at 32 threads at most 3% of tasks on five of the six ontologies, but 10 of 72 on dl-6999. For tasks under a millisecond,
dispatch and the sequential merge of results are visible: el-1493 at 64 threads has 0.23 s of `p1`
with batch maxima of 0.13 s.

## What it shows and does not

- The scheduler was the largest removable loss in `p1`; the sequential parts are the largest in the run.
- Not identified: the in-process slowdown of item 3. Candidates, none tested: memory freed by another
  thread than the one that allocated it, page faults on growing per-thread heaps, placement of threads
  on virtual CPUs. Hardware counters are not accessible on this machine. Pinning 8 threads to CPUs 0-7
  made el-8864 and dl-6999 40 to 80% slower per task and left el-13578 unchanged; unexplained.
- The `batch_wall` and `start_delay` readings of the first timing run were wrong (the compiler moved
  the timer calls) and are not used.
- Not measured: other window sizes, the other 8 tasks with the window, repeated runs.

## Next

1. Use the window, not batches, when this is released.
2. For the whole run: `KB.define` and the ABox consistency check, then the subsumption phase of the few ontologies where one test
   is long (dl-13762 runs 7 tests; parallel tests cannot help below the longest).
3. Item 3 on a physical machine with hardware counters.
