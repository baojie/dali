# Summary: profile-driven optimization rounds (v0.36 to v0.43) and the speed of every version

## Question and baseline

Where does classification of real ontologies spend its time, can it be made faster without weakening the
checker, and how much faster is each release? Workload: 14 ORE 2015 ontologies (EL 9612, 1493, 4655, 3313,
15793, 13578, 8864, 2129; DL 15944, 8744, 6817, 13762, 6999, 9772), run through the `daliowl` executable.
Machine class: a shared server with 1 TB of memory, Lean 4.36.0 for all builds (the repository pins 4.37.1).
Metric: user CPU seconds (`/usr/bin/time -f %U`), one process per ontology, 6 at a time, 150 s limit.
Each change was compared with a binary built from its parent commit.

## Reproduce

Build `daliowl` from a release tag (`git archive <tag>`); run each task file as standard input; sort the
output and compare checksums across versions. `scripts/plot-versions.py` draws the figure from the measured
times. Details and the table of every version: [speed by version](../2026-12-26-version-speedup.md).
Profiling method and every step: [profile notes](../2026-12-25-profile-ore.md).

## Results

Kept (sum over the 14 tasks unless stated; outputs identical on all 14 and `dalitest` printing the same
counts after each):

| Version | Change | Effect |
|---|---|---|
| 0.36.0 | role inclusion and transitivity by adjacency rows (`allNear`, proved `allNear_eq`) | DL 6817 23.5 s to 15.9 s |
| 0.37.0 | `nomTwice` table looked up before it is changed, so it is not copied | DL 6817 15.9 s to 6.6 s, EL 3313 6.7 s to 3.6 s |
| 0.39.0 | duplicates removed in one pass with a hash set (`dedupNatSet`, proved equal to `eraseDups`) | EL 13578 9.0 s to 5.7 s |
| 0.43.0 | sparse candidate rows in `refine` | 90.5 s to 82.8 s |
| 0.45.0 | axioms indexed by the name they need (`Dali/Index.lean`); relevant axioms and `fixDefs` without scanning the whole knowledge base | 85.2 s to 69.1 s; EL 8864 15.8 s to 7.3 s; DL 6817 6.0 s to 7.1 s (not the new code: see the profile notes, step 13) |

Tried and not kept, with measurements in the profile notes: a hash set for the tableau clash test, pointer
equality in `contains`, dedupe of `refine` by signature, candidate rows as bytes, parallel batches of
satisfiability tests (4 to 10 times the user CPU for a small change in wall clock; see also
[the parallel survey](2026-12-26-parallel-survey.md)). Three further candidates (an index for
`relevantSet`, per-node concept sets in `View`, bit rows for `refine` and `sub`) were judged to need a
design change and were not started.

Every release on the same 14 tasks (lower bounds where tasks timed out): 0.17 at least 1908 s (12 time out),
0.20 at least 1274 s (7), 0.24 to 0.27 at least 1040 s (4), 0.28 668 s, 0.29 372 s, 0.30 239 s, 0.34 145 s,
0.37 130 s, 0.38 92 s, 0.39 90 s, 0.42 93 s, 0.43 86 s, 0.44 86 s, 0.45 70 s. Every finished run gives the same answer in every
version. 0.42 is 4 percent slower than 0.39 here; its additions target nominals and large models. Versions
before 0.17 do not have the datatypes of the task format and were not measured; for 0.17 to 0.27 the
benchmark program of 0.28 was copied in, with two lines removed for 0.17 to 0.24 (see the speed document).

## What this shows and does not show

- The gain is on one workload of 14 ontologies chosen for the profile, on one machine, in user CPU. It is not
  the ORE 2015 pass count: the number of ontologies classified within 300 s was not remeasured for 0.43.
- Sums of versions with timeouts are lower bounds, so ratios involving them are lower bounds.
- The remaining profile has no cost above 20 percent that a local change removes; the rest needs design
  changes. Nothing in it is shaped for a GPU (see [the survey](../2026-12-25-gpu-literature.md)).

## Next

Done in 0.45.0 (the index of axioms, note [axioms indexed by name](../note/implemented/2026-12-26-axioms-indexed-by-name.md)).
What is left in the profile after it is not yet looked at; start with a new `perf` of the 0.45 binary. Notes:
[sparse rows](../note/implemented/2026-12-26-sparse-candidate-rows.md),
[byte rows](../note/rejected/2026-12-26-byte-rows-for-refine.md).
