# Speed of each version on the same tasks (2026-12-26)

![user CPU per version](img/2026-12-26-version-speedup.svg)

The figure is made by `scripts/plot-versions.py`. Left: the sum of the user CPU seconds over the 14
profiling tasks; right: each task on a log scale.

## Standard

- Executable: `daliowl` (classification of an ORE 2015 ontology, `OwlBench.lean`), built from the source
  of each release tag with the same Lean toolchain (4.36.0) on the same machine.
- Tasks: the 14 profiling tasks of `2026-12-25-profile-ore.md`: EL 9612, 1493, 4655, 3313, 15793, 13578, 8864, 2129 and
  DL 15944, 8744, 6817, 13762, 6999, 9772.
- Measure: user CPU seconds (`/usr/bin/time -f %U`), one process per task, 6 tasks at a time, limit 150 s.
  No task reached the limit in any version.
- Correctness: the sorted output of every task has the same checksum in all 14 versions. The speedups
  change no answer.
- Versions: 0.17, 0.18, 0.19, 0.20, 0.22, 0.24, 0.26, 0.27 and 0.28 to 0.45 (0.44 and 0.45 were measured the next day with the same method). 0.40 and 0.41 changed readers and the command
  line, not the classifier, and are left out. Before 0.28 the benchmark program had no classification
  input, so the benchmark program of 0.28 (about 20 lines) was copied into the older source trees. For
  0.20 to 0.24 two further lines of it were removed: the pattern data range (the tasks use none) and the
  `geMax` option of `isSatI`, which those versions lack. The classifier of each version is untouched.
  For 0.17 to 0.19 the `Dali.Define` import and its use were removed too (the module appears in 0.20).
  0.16 and earlier are not measured: their expressivity is below what the task format needs (0.15 first has
  data ranges, 0.17 first has dates and times in the data types; before 0.15 there are no datatypes), so
  the benchmark program does not compile against them.
- Timeouts: before 0.28 some tasks do not finish in 150 s. They are counted as 150 s, so the sums of those
  versions are lower bounds (hatched in the figure, with the number of timeouts).

## Result

| version | sum of 14 tasks (s) | timeouts | time relative to 0.45 |
|---|---|---|---|
| 0.17 | at least 1908 | 12 | at least 27.2x |
| 0.18 | at least 1946 | 12 | at least 27.8x |
| 0.19 | at least 1915 | 12 | at least 27.3x |
| 0.20 | at least 1274 | 7 | at least 18.2x |
| 0.22 | at least 1142 | 6 | at least 16.3x |
| 0.24 | at least 1040 | 4 | at least 14.8x |
| 0.26 | at least 1054 | 4 | at least 15.0x |
| 0.27 | at least 1045 | 4 | at least 14.9x |
| 0.28 | 668 | 0 | 9.5x |
| 0.29 | 372 | 0 | 5.3x |
| 0.30 | 239 | 0 | 3.4x |
| 0.31 | 227 | 0 | 3.2x |
| 0.32.1 | 195 | 0 | 2.8x |
| 0.33 | 183 | 0 | 2.6x |
| 0.34 | 145 | 0 | 2.1x |
| 0.35.1 | 144 | 0 | 2.1x |
| 0.36 | 141 | 0 | 2.0x |
| 0.37 | 130 | 0 | 1.9x |
| 0.38 | 92 | 0 | 1.3x |
| 0.39 | 90 | 0 | 1.3x |
| 0.42 | 93 | 0 | 1.3x |
| 0.43 | 86 | 0 | 1.2x |
| 0.44 | 86 | 0 | 1.2x |
| 0.45 | 70 | 0 | 1.0x |

Main steps: 0.28 sets the ABox aside with a proof (the largest single drop, and the point where every
task finishes), 0.29 enhanced traversal, 0.30 to 0.31 name ids and `refine` reading labels, 0.32 to 0.34 faster
model checking (row indexes), 0.36 and 0.37 role checks by rows and `nomTwice`, 0.38 pre-model reuse,
0.43 sparse candidate rows, 0.45 axioms indexed by the name they need (the checker's filter of relevant axioms and the repair of defined names).

0.42 is 4% slower than 0.39 on this set: it added a test on the class axioms alone and hash sets in the
checker, which pay off on ontologies with nominals and on large models rather than on these 14 tasks; the
difference is of the size of the run-to-run noise on the long tasks, and 0.43 is below 0.39 again.
