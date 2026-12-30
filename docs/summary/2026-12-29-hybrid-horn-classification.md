# Hybrid classification of Horn and nearly Horn DL ontologies (v0.62.0)

## Where did the time go?

In v0.61.1 (20a027f), `ELBuild` indexes all inclusions. A constructor it cannot
expand does not abort the entire certificate. The search can still reach its fuel
limit. The certificate counter counts indexed facts between names, including
facts with top and bottom, so it is not the number of output pairs.

Of 82 baseline timeouts in the selection below, 31 never printed a certificate
line, 49 printed one but did not reach phase 2, and 2 reached phase 2. On
ore_ont_13444 the certificate was ready in 0.164 s (28,119 facts), on 11623
in 3.672 s (33,476), and on 1016 in 3.986 s (38,886). All three entered
phase 1 with no model. Positive proofs alone could not settle those tests.

## Changes and limits

- Propagate inverse edges while building the proposal. Merely relaxing the
  fragment test left the graph of 13444 short of the required role closure.
  With reversed edges on the work list the graph passes and covers all names.
- On 11623 and 1016 the first proposals violated functional restrictions
  on roles `n308` and `n11` respectively (interned names). A second attempt
  excludes sources with multiple targets for such a role, then checks the
  entire TBox. Both proposals now pass on retry. Both classifications still
  time out on the remaining tests. Missing nodes are never evidence of
  unsatisfiability. A proved single-target shortcut avoids a domain scan for
  every node and positive upper bound.
- With tracing on, report the first failing inclusion or chain found after
  rejection. On 13071 the projection violated a disjunctive right side and
  the retry violated the converse inclusion. It finished through the original
  path. On 10951 preparation after the consistency search took the run to
  198.542 s before hybrid classification. Neither is a reliable speedup.
- 16303 reached TBox classification after consistency testing and gained a
  checked model of 4,260 nodes. On 2313 the remaining tests still timed out.
  The group-size probes in phase 1 are unchanged.

## Workload and method

One shared 32-thread workstation, Lean 4.36, both builds on the same host.
For the main experiment run one large input at a time with 16 GB, no swap,
and 200 s per worker, with `DALI_ON=trace`. Reuse the same JSON from
`ore.task` for both builds. Time the worker including input and output,
excluding conversion and reference comparison. Runs were batched by version.
Wall time varies with load. The totals are sums over the intersection of
completed inputs, excluding timeouts. A completion requires no unknowns.

Use `scripts/fetch-ore2015.sh` and `python3 -B scripts/ore-horn.py names.txt
counts.tsv 1`. Keep counts from zero through ten. The 129 large inputs
come from the 150 entries above 10,000 logical axioms in `dl/classification`.
The small selection is the nine qualifying timeouts from the earlier
v0.61.1 run at 180 s. The [historical roster](../note/implemented/2026-12-29-hybrid-horn-classification.md)
comes from **pure_dl/classification**, a different track. Thirteen entries
already occurred in the selection. Add the other 60 exactly once.

| Selection | Size | v0.61.1 | v0.62.0 | Common | Old seconds | New seconds |
|---|---:|---:|---:|---:|---:|---:|
| Small timeouts | 9 | 2 | 4 | 2 | 215.75 | 220.49 |
| Large DL | 129 | 99 | 105 | 99 | 1,958.64 | 700.38 |
| Additional historical inputs | 60 | 15 | 23 | 15 | 192.66 | 69.91 |
| Union | 198 | 116 | 132 | 116 | 2,367.05 | 990.77 |
| Historical Horn subset | 59 | 19 | 27 | 19 | 483.05 | 94.93 |
| Historical nearly Horn subset | 14 | 1 | 1 | 1 | 20.00 | 18.13 |

All baseline completions were retained. The last two rows are subsets of the
union. No new completion on the 14 nearly Horn inputs. The two common small
inputs took slightly longer in this run.

New completions by ORE ID and worker seconds:

| Small | Large DL | Additional historical |
|---|---|---|
| 13444 (0.341) | 10951 (198.639) | 10125 (32.326) |
| 16303 (10.371) | 12087 (7.331) | 12208 (7.953) |
| | 13071 (157.472) | 14881 (3.242) |
| | 16444 (27.985) | 16586 (23.784) |
| | 4205 (14.758) | 2121 (47.587) |
| | 7956 (178.795) | 2454 (0.177) |
| | | 2578 (0.483) |
| | | 3274 (12.137) |

## Reference checks

Use `scripts/Reference.java` with HermiT, remove blank output lines, sort
both TSV files with `LC_ALL=C sort -u`, and run `comm -23` and `comm -13`
on disk. This compares subsumptions, unsatisfiable classes and the consistency
verdict without holding two large sets of pairs in memory.

All 16 new answers and 25 common answers matched HermiT in both directions.
The other 91 common outputs were byte-for-byte identical to v0.61.1.
For ore_ont_2121, HermiT timed out at 600 s on the first attempt. A retry
with a 13 GB Java heap and a longer limit finished. After separating the JVM
thread dumps preceding the TSV, all 10,478 subsumptions matched.

## Regression checks

Run `scripts/ore.py run --track dl/classification --reference hermit
--max-axioms 10000 --timeout 180 --memory 3G --jobs 4` and repeat for
`el/classification` with ELK. Each track had 165 entries. DL passed
141 then 143 (gains 13444 and 16303), with 4 unsupported and 1 partial in
both versions. EL passed 164 then 165. No losses or wrong answers. EL 10749
was at the deadline: timeout / 167.672 s in the batch and timeout / 178.817 s
on separate reruns. This is not evidence of a hybrid speedup on EL.

Build and run `dalitest`, then run `scripts/stage1.sh` and
`PYTHONPATH=scripts python3 -B -m unittest discover -s tests`.
The inverse chain and functional role cases passed, including a satisfiable
class omitted by the restricted proposal. Random counts were 2691/309/0,
2698/302/0, 2793/200/7 and 2518/464/18. SHOQ 2610/390, zero disagreements.
KRSS 5 passed. DIG 45 passed, 0 wrong, 3 unknown, 1 unsupported. All 76 unit
tests passed. The nine theorems from the v0.47.0 audit plus the local checker
and index lemmas and `oneTarget_bound` use only propext, Classical.choice and
Quot.sound. Both editions of the notes and the lecture 11 and 13 slides built.
