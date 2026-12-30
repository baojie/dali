# Functional witnesses in hybrid classification (v0.63.0)

## Which Horn inputs still time out?

Reuse the [A6 selection and 200 s runs](2026-12-29-hybrid-horn-classification.md)
of v0.62.0 (1c211d6). Apply the left and right tests in `scripts/ore-horn.py`
to the normalized JSON premises. Count an input once per constructor
if any premise contains an inverse declaration, a universal restriction,
or a maximum cardinality of one. The columns overlap. These counts
measure syntax. They cannot assign causality to a constructor.

| Selection | Timeouts | Inverse | Universal | At most one |
|---|---:|---:|---:|---:|
| Historical 59 Horn | 32 | 29 | 21 | 22 |
| Historical 14 nearly Horn | 13 | 11 | 10 | 9 |
| All 198 | 66 | 56 | 45 | 44 |
| Horn among the 66 | 49 | 42 | 32 | 33 |
| Nearly Horn among the 66 | 17 | 14 | 13 | 11 |
| Horn reaching classification tests | 24 | 19 | 15 | 14 |

Of the 24, 21 reached phase 1 only and three reached phase 2. Eight
contain all three constructs. Four have only functionality among these
constructs. Their first graph failed a functional upper bound, as did
the first graph for two inputs with inverse roles and functionality.
In all six, dropping sources produced an accepted graph and left phase 1
unfinished. On 12012 the failed inclusion used a universal restriction.
That case belongs to the next step.

## Separate follow-up for the other 25 Horn timeouts

Classify by the last completed marker under `DALI_ON=trace`. No input
stopped during reading or with the consistency tableau as its final marker.
Trace locations bound the interval of the stall. They do not identify
an individual hot function.

| Last marker and remaining work | Count | ORE identifiers |
|---|---:|---|
| Abstraction counted types, no type model reported | 12 | 10127, 10697, 12203, 14221, 15536, 15791, 16701, 2622, 3164, 3914, 4187, 9958 |
| Abstraction unfolded, no acceptance reported | 3 | 12901, 15725, 4510 |
| Prepared, no EL model result yet | 5 | 14572, 14742, 16744, 9724, 8737 |
| EL model result, no pre-model result yet | 5 | 11207, 14556, 15615, 3658, 4572 |

14742 had already passed abstraction. On 11207 the preparation marker
appeared at 197.672 s, leaving less than three seconds. Profile the earlier
work as well before attributing the timeout to the pre-model.

## Shared witnesses at 200 s

Compare v0.62.0 and v0.63.0 on the same 64-core CPU server, Lean 4.36.0.
Build `daliowl` for each version. Use the six JSON tasks from `ore.task`,
one pair per input, six pairs in parallel. Alternate which binary runs
first. Run one worker at a time in each pair with `DALI_ON=trace`,
one Lean thread, 12 GiB per scope and no swap. Time from process launch
through output, excluding conversion and reference comparison.
The small-input regression ran alongside these pairs.

| ORE | v0.62.0 | v0.63.0 seconds | Subsumption tests left | HermiT |
|---|---|---:|---:|---|
| 11623 | timeout | 2.976 | 7 | equal |
| 1016 | timeout | 4.483 | 3 | equal |
| 16669 | timeout | 3.828 | 3 | equal |
| 786 | timeout | 15.247 | 1 | unchecked |
| 11629 | timeout | timeout | — | — |
| 9855 | timeout | timeout | — | — |

Remove blank lines, sort the TSVs on disk with `LC_ALL=C sort -u` and
compare with `comm -23` and `comm -13`. Both differences were empty on
the three checked gains. HermiT produced no answer for 786 within 900 s.
All four completions had one satisfiability test, zero unknowns and
a checked model. The existing certificate left few phase 2 tests.
The functional certificate rule can wait. No change to ELCert or its proof.

Redirecting only exact roles left out demands on subroles. Including
subroles solved the first four cases. On 11629 and 9855, inverse edges
can recreate a collision even after the existential requirements have
been redirected. The released code skips this attempt when a globally
functional role occurs in an inverse declaration. Handling those edges
and universal restrictions remains open in [A7](../note/proposed/2026-12-30-horn-shiq-saturation.md).

## Regression checks

Use the EL and DL classification orders with at most 10,000 logical
axioms from the ORE metadata. Run as above with 180 s, tracing off,
12 concurrent pairs and one run per distinct input. EL passed 165/165
in both versions against ELK. DL passed 144 then 146 of 165, gaining
1016 and 11623. Both versions had four unsupported and one partial
DL answer. No losses or disagreements. The earlier borderline EL 10749
passed in 161.328 and 153.999 s.

The new tests check source isolation, subroles and label propagation.
The four random baselines were 2691/309/0, 2698/302/0, 2793/200/7 and
2518/464/18. SHOQ was 2610/390 with zero disagreements. DIG was 45/0/3/1.
All 76 Python tests passed. The nine main theorem audits and seven further
checks including `ELCert.check_sound` showed only propext, Classical.choice
and Quot.sound. Both editions of the notes and lecture 13 slides built.
