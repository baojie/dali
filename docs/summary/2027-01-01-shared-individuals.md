# Checked models for the fifteen stalled abstractions

## Method

Compare v0.66.0 (938dd57) with the new proposals on the same shared
64-core CPU server, using Lean 4.36.0. Feed cached ORE 2015 classification
JSON from ore.task into daliowl, one Lean thread per input, DALI_ON=trace,
12 GiB without swap per scope and a 200 s wall limit. Run the parent
in two batches and the new build in one batch of 19. Concurrent work
varied. These are individual observations, including TSV output.

## Results

Every parent run timed out. All eighteen completions had zero unknowns.
Run Reference with HermiT on the original files with a 9 GiB Java heap
and a 300 s cutoff. Remove blank lines and use LC_ALL=C sort -u on both
TSVs, then comm -23 and comm -13. Both differences were empty for every
completion. Rows count distinct nonempty output lines.

| ORE | Previous group | Seconds | Rows |
|---|---|---:|---:|
| 10127 | types | 0.96 | 512 |
| 10697 | types | 1.97 | 506 |
| 12203 | types | 2.59 | 733 |
| 14221 | types | 0.74 | 549 |
| 15536 | types | 0.60 | 541 |
| 15791 | types | 0.16 | 273 |
| 16701 | types | 1.19 | 3068 |
| 2622 | types | 1.55 | 424 |
| 3164 | types | 1.44 | 733 |
| 3914 | types | 22.19 | 20682 |
| 4187 | types | 1.76 | 494 |
| 9958 | types | 2.60 | 1930 |
| 12901 | unfolded | 1.09 | 281 |
| 15725 | unfolded | 0.98 | 774 |
| 4510 | unfolded | 2.36 | 373 |
| 11207 | pre-model | 1.84 | 1375 |
| 14556 | pre-model | 0.55 | 385 |
| 3658 | pre-model | 2.91 | 944 |
| 4572 | pre-model | timeout | — |

On 3914 the one-object trial fails. Saturating 1,131 types gives a
13,822-node graph for 658,369 individuals. The other seventeen gains
used one object. This graph proves consistency only. The classification
still checks the TBox separately under the existing split conditions.
The [implementation note](../note/implemented/2027-01-01-shared-individuals.md)
explains the fallback. On 4572, different addresses under a functional
property need distinct subjects. Try keeping the individuals separate.

## Checks

Tests include distinct literal and object nodes, disjoint types and
conflicting assertions. Random counts remained 2691/309/0, 2698/302/0,
2793/200/7 and 2518/464/18. SHOQ gave 2610/390 and no disagreement.
All 76 Python tests passed. The nine axiom audits from the
[previous round](2027-01-01-neighbor-scans.md) were unchanged.
Both course editions and the lecture 12 decks compiled.
The same small-input comparison as v0.66.0 gave identical output
digests for 308 completions and the same 13 timeouts. Four inputs
had no cached JSON.
