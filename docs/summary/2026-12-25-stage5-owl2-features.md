# Stage 5: OWL 2 features, v0.12.0 to v0.17.0

Written after the fact on 2026-12-25 from the CHANGELOG and the README tables at each release.

## Question and baseline

Which SROIQ(D) features does each version add, and what do they decide on the test suites?
Baseline: v0.11.0. Workload: W3C OWL 2 Direct Semantics DL tasks at 15 s per task; WebOnt and Liebig
at 120 s; DL'98 at 300 s per ontology; all 2026-12-21.

## Reproduce

`scripts/fetch-owl2.sh`, then `scripts/stage5.sh`; `scripts/stage3.py` and `scripts/dl98.sh` for the
others, at the release tag.

## Results

| Version | Added | Approved (350) | Extracredit (31) | Proposed (9) | No status (21) | WebOnt (281) | Liebig (31) |
|---|---|---:|---:|---:|---:|---:|---:|
| 0.12.0 | NN, test harness | 200 | 6 | 2 | 13 | 114 | 27 |
| 0.13.0 | role chains | 208 | 6 | 3 | 15 | 114 | 27 |
| 0.14.0 | Self, role axioms | 226 | 6 | 3 | 16 | 114 | 27 |
| 0.15.0 | data values | 309 | 8 | 5 | 19 | 155 | 29 |
| 0.16.0 | keys | 320 | 8 | 5 | 19 | 155 | 29 |
| 0.17.0 | dates, XML literals | 332 | 8 | 9 | 19 | 155 | 29 |

No wrong answer in any row. DL'98 stayed at 23 of 31 (21 exact, two errata, eight timeouts).
At 0.17.0 Approved had one unknown and 17 timeouts, Extracredit 8 unknown and 15 timeouts, and no
Approved or Extracredit task was unsupported.

## What it shows and does not

Data values were the largest block of unsupported tasks. The NN rule gained nothing measurable.
Reading a task does not mean deciding it: from 0.15.0 timeouts grew as unsupported tasks shrank.
Proofs cover the KB as translated by the unverified readers.

## Next

Performance: see [the optimization rounds](2026-12-25-optimization-rounds-v0.18-v0.24.md). Notes:
`docs/note/implemented/2026-12-21-*.md`.
