# Search optimization rounds, v0.18.0 to v0.24.0

Written after the fact on 2026-12-25 from the CHANGELOG, design.md, the README tables at each release
and the agent session record.

## Question and baseline

Can the timeouts left after the feature stage be removed without changing what is trusted?
Baseline: v0.17.0. Workload: OWL 2 tasks at 15 s, DL'98 at 300 s per ontology, WebOnt and Liebig at
120 s, modularity at 60 s per worker call; 2026-12-21 and 12-22.

## Reproduce

At each tag: `scripts/stage5.sh`, `scripts/stage3.py`, `scripts/stage4.sh`, `scripts/dl98.sh`.

## Results

| Version | Change | Approved (350) | Extracredit (31) | DL'98 (31) | WebOnt (281) | Liebig (31) | Modularity (9) |
|---|---|---:|---:|---:|---:|---:|---:|
| 0.17.0 | baseline | 332 | 8 | 23 | 155 | 29 | 1 |
| 0.18.0 | disjunction order | 341 | 8 | 25 | 157 | 29 | 2 |
| 0.19.0 | finder memory | 341 | 8 | 30 | 157 | 29 | 3 |
| 0.20.0 | definitions, shared tables | 347 | 13 | 31 | 161 | 29 | 3 |
| 0.21.0 | indexes | 347 | 14 | 31 | 161 | 29 | 3 |
| 0.22.0 | cheaper steps | 347 | 14 | 31 | 161 | 29 | 3 |
| 0.23.0 | conflicts first | 347 | 14 | 31 | 161 | 29 | 3 |
| 0.24.0 | learning, blocking | 350 | 15 | 31 | 162 | 31 | 5 |

No wrong answer at any release (WebOnt also has one erratum from 0.24.0). DL'98 total time: 624 s
before 0.22.0, 401 s at 0.22.0, 399 s at 0.23.0, 235 s at 0.24.0. SWEET: 46 s before 0.20.0, 7 s at
0.20.0, 4 s to 1 s in 0.21.0 on the development machine.

## Failed and not measured

- A bit-mask prefilter gave nothing; ∃r.{o} always first made SWEET seven times slower.
- A candidate of 0.21.0 made one test three times slower (big-number division of hashes).
- A first version of 0.24.0 blocking left 11 DL'98 hierarchies undecided and timed out Liebig 2b.
- Several timings had to be discarded because a failed build left the old binary in place.

## What it shows and does not

Step cost (0.19.0, 0.22.0) and search order or learning (0.23.0, 0.24.0) solve different inputs;
faster steps alone did not solve wine or Galen. The suites are small conformance and benchmark
sets, so this says little about real ontologies; ORE 2015 measurements start at 0.28.0.

## Next

Remaining: WebOnt 662 to 664, numbers above 255, wine's margin. Notes:
`docs/note/implemented/2026-12-21-disjunction-order.md` to
`docs/note/implemented/2026-12-22-checked-conflict-learning.md`.
