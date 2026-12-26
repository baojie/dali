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
- Versions: 0.28 is the first with classification of real ontologies; 0.40 and 0.41 changed readers and the
  command line, not the classifier, and are left out.

## Result

| version | sum of 14 tasks (s) | speedup over 0.28 |
|---|---|---|
| 0.28.0 | 667.7 | 1.00x |
| 0.29.0 | 371.5 | 1.80x |
| 0.30.0 | 239.1 | 2.79x |
| 0.31.0 | 227.2 | 2.94x |
| 0.32.1 | 195.3 | 3.42x |
| 0.33.0 | 183.4 | 3.64x |
| 0.34.0 | 144.8 | 4.61x |
| 0.35.1 | 143.9 | 4.64x |
| 0.36.0 | 140.7 | 4.74x |
| 0.37.0 | 130.1 | 5.13x |
| 0.38.0 | 92.3 | 7.23x |
| 0.39.0 | 89.7 | 7.44x |
| 0.42.0 | 93.4 | 7.15x |
| 0.43.0 | 85.5 | 7.81x |

Main steps: 0.29 enhanced traversal, 0.30 to 0.31 name ids and `refine` reading labels, 0.32 to 0.34 faster
model checking (row indexes), 0.36 and 0.37 role checks by rows and `nomTwice`, 0.38 pre-model reuse,
0.43 sparse candidate rows.

0.42 is 4% slower than 0.39 on this set: it added a test on the class axioms alone and hash sets in the
checker, which pay off on ontologies with nominals and on large models rather than on these 14 tasks; the
difference is of the size of the run-to-run noise on the long tasks, and 0.43 is below 0.39 again.
