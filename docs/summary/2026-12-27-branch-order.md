# Would a better branch order solve the timeouts? (experiment, not released)

Note: `../note/rejected/2026-12-27-llm-branch-oracle.md`. Scripts and the experimental switches:
`2026-12-27-branch-order/`.

## Question and baseline

Before asking a language model (or any oracle) to choose branches: is there a choice of branches under
which the tests that time out finish? Baseline: v0.50.0 code with three switches (`switches.diff`):
`DALI_SEED` flips the side of each open disjunction at random and rotates which disjunction of a node is
split first; `DALI_TRACE` names the running test; `DALI_ONLY` runs one test. A 128-core server, 32 in
parallel, 8 GB each.

## How to reproduce

Apply `switches.diff`, build `daliowl`, and run the scripts from the repository root with
`timeouts.tsv` (track and file name of the 27 ontologies up to 10,000 axioms that time out at 180 s).

## Results

- Whole classification, 27 ontologies, 25 seeds (seed 0 is the normal order), 180 s: 675 runs, all
  timeouts.
- Where the time goes with the normal order: in 7 no test is reached (consistency or pre-model does
  not finish), in 8 the pre-model takes most of it, in 3 there are too many cheap tests, in 9 a few
  large tests or group tests.
- Single slow tests, 25 seeds each, 300 s:

| Test | Normal order | Other seeds |
|---|---|---|
| 6198, three subsumptions | unsat in 81 to 88 s | 24 of 24, 80 to 82 s |
| 1603, two names | unknown in 35 to 46 s | all unknown, about 30 s |
| 3231, two names | unknown in 33 s | all unknown, about 32 s |
| 13444, one name | sat in 220 s | 24 of 24, 200 s and more |
| 1016, one name | sat in 23 s | 0 of 24 finish |
| 2313, ⊤ | unknown in 167 s | 0 of 24 finish |
| 9540, ⊤ | timeout | 22 of 24 sat, 184 s and more |

## What it does and does not show

- No seed made a test much faster than the normal order. One test (9540) finishes only under other
  orders, two only under the normal one.
- Random orders sample very few of the possible decision sequences, so this does not bound what a
  precise oracle could do. It shows that good orders, if they exist, are not common.
- Only disjunctions were varied, not merges, choices for ≤ or the order of nodes.
- Times were taken with 32 runs in parallel.

## Next

The time is in pre-model construction, the size of the graphs and the number of tests; work there.
