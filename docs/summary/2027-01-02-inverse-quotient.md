# Inverse functionality and separation on 11629 and 9855

Both timed out in 180 s at v0.62.0 and v0.70.0 in the
[paired comparison](2027-01-02-ore-full.md). Try the
[representative construction](../note/rejected/2027-01-02-inverse-quotient.md)
in the merge branch of v0.70.0. Build daliowl with Lean 4.36.0.
Use ore.task JSON, DALI_ON=trace, one Lean thread per process, 12 GiB,
no swap, 200 s, one process for each input in parallel.

| Input | Unions per pass | Accepted nodes | Certificate facts | Phase 2 candidates |
|---|---|---:|---:|---:|
| 11629 | 4300, 1815, 715, 79, 4, 0 | 6189 | 171451 | 21007981 |
| 9855 | 4298, 1815, 715, 80, 4, 0 | 6198 | 171535 | 21008148 |

The unchanged checker accepted both graphs. Phase 1 needed just one
test on each. In phase 2 a single subsumption test took 28.330 and
28.309 seconds respectively. Both classifications reached the timeout
without an answer. Keep the current fallback. The remaining problem
is separating names that the merged witnesses put on the same node.
