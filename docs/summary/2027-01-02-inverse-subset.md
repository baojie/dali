# When 0/88 hides a deterministic expansion

On the [v0.71.1 inputs](2027-01-02-pure-dl-triage.md), isolate each
individual classification test by logging its internal name and elapsed
time. In a diagnostic build count calls to nnStep and actions before
execution, first and second recursive children of splits, and peak graph
size. Reset at each outer search. Use DALI_ON=trace, one Lean worker and
a separate 12 GiB scope with swap disabled per run.

On 13581 the initial model already covers top. Bottom closes in one
action (52 microseconds). The first slow individual query, n172, takes
22.06 s and consumes all 100,000 actions. There are 95,602 label additions,
4,398 new successors, 4,399 nodes at peak, zero splits, zero backtracks,
zero merges and 9,673,401 calls to nnStep. Calls include unsuccessful
inspections. The trace reports progress in batches, so 0/88 alone cannot
identify the query. On 12723 even a prefix of 24,000 actions contained
3,284 splits and 2,103 backtracks.

An unconditional fold left 20 unresolved on 6298. Use the
[checked proposal with fallback](../note/implemented/2027-01-02-inverse-subset.md)
instead. All twelve previously timed out at 180 s. Run the uninstrumented
candidate to 200 s and compare distinct nonempty rows against HermiT.

| ID | seconds | rows | extra | missing |
|---:|---:|---:|---:|---:|
| 13581 | 2.73 | 512 | 0 | 0 |
| 1445 | 3.53 | 512 | 0 | 0 |
| 14684 | 3.58 | 512 | 0 | 0 |
| 7584 | 3.65 | 486 | 0 | 0 |
| 11554 | 20.65 | 548 | 0 | 0 |

All five had zero unknowns. 6298, 6446, 13219, 12723, 15526, 9786 and
8273 still timed out. This changes no checker or proof. The one-node
inverse cycle guard, Lean build, axiom audit and 76 Python tests passed.
Random suite counts matched v0.71.1.

On the separate 325-input EL/DL regression up to 10,000 axioms (20
concurrent jobs, 180 s, four unavailable inputs), 3231 now finished and
7052, 9540 and 10594 crossed the cutoff. All other return codes and
output hashes matched. Repeating those three with 360 s gave byte-identical
outputs in 161/161, 181/178 and 187/192 s (old/new, rounded).
