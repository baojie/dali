# Summary: the sliding window of parallel satisfiability tests (L4) no longer pays

## Question and baseline

Roadmap step L4: put the sliding window of the experiment in
[`2026-12-26-parallel-scaling.md`](2026-12-26-parallel-scaling.md) (3.7 to 5.4 times on the satisfiability phase with 8 threads)
into `classifyCore` of the current tree, so that single tests run on up to `4 × threads` workers and results are taken in name order.

Baseline: the tree at `a42e76a` (group tests v0.48.0, EL model v0.49.0, sparse hierarchy v0.50.0), Lean 4.36, the shared 128-CPU
machine (load 6 to 9). Workload: 11 ORE 2015 tasks, one run per setting, wall limit 100 to 120 s.

## What was built

A prototype switch `DALI_THREADS=N` (0 = off): shared objects (`K.prep`, pre-model, TBox preparation) marked persistent,
`Task.spawn` for the single test (test plus model check) of the names ahead, results taken in order, a name that an earlier model made known dropped.
Group tests stayed sequential. The prototype was not committed (see below).

## Results

Outputs were identical (sorted md5) on all 11 tasks, with 0 and with 8 threads.

| Task | wall, 0 threads (s) | wall, 8 threads (s) | user, 8 threads (s) |
|---|---:|---:|---:|
| 5894 | 13.1 | 14.4 | 23.1 |
| 15297 | 13.6 | 13.2 | 16.4 |
| 13153 | 13.3 | 12.9 | 16.1 |
| 6310 | 3.0 | 2.7 | 2.7 |
| 8595 | 13.1 | 13.4 | 16.4 |
| 10874 | 40.3 | 38.7 | 102.1 |
| 13578, 8864, 6999, 9612, 2129 | 0.1 to 1.6 | 0.1 to 1.7 | up to 9.5 (6999) |

## What it shows

- The wall time does not move (within noise, 5 of 6 large tasks within ±5%), while the CPU time grows up to 2.5 times (10874: 40 s to 102 s of CPU).
  Threads are busy with tests whose answers the group tests or an earlier model make unnecessary, or with work that does not shorten the critical path.
- Reason: since v0.48.0 and v0.49.0 the satisfiability phase of these tasks is short (the five tasks of the earlier experiment now take 0.1 to 1.6 s in total);
  the time is in other phases (the pre-model, the ABox check, the subsumption phase), which the window does not touch.
- So the premise of L4 (the satisfiability phase is the large sequential part) held before the group tests and holds no longer.

## Not measured

The tasks where the satisfiability phase still dominates (if any; L0 should say), repeated runs, other window sizes, and the window over the
subsumption phase, which is where the time now is and which the roadmap lists as the second half of L4.

## Next

L4 on the subsumption phase, after L0 (phase accounting by the other session) shows its share. The code is not kept: a switch that burns 2.5 times the CPU
for no gain is dead weight. Note: [`../note/rejected/2026-12-27-window-on-satisfiability-phase.md`](../note/rejected/2026-12-27-window-on-satisfiability-phase.md).
