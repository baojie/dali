# Functional collisions on 14572 and 9724

## Setup

Compare v0.67.0 (ead2412) and v0.68.0 on a shared 64-core CPU server
with Lean 4.36.0. Build daliowl, feed the same cached ORE 2015 JSON,
one Lean thread per task, DALI_ON=trace, two targets in parallel,
200 seconds, 12 GiB per process without swap. The versions ran in
separate batches alongside regression work.

## Before and after

Both inputs have 9,966 left conjunctions, 674 upper bounds and 58
transitive roles. Record thread apply all bt 32 under GDB at two-second
intervals. Both parent runs showed EL.saturate in 14 of 15 samples.
With a temporary counter every 250,000 queue entries on 14572,
10,500,000 processed entries already corresponded to 16,803,114
recorded edges. Neither parent run produced a model marker at 200 s.

With [early rejection](../note/implemented/2027-01-01-functional-collisions.md),
both accepted a restricted graph of 13,806 nodes and indexed 499,982
certificate conclusions. They reached the first satisfiability batch
for 23,138 names. **Both still timed out.** Peak resident size increased
from about 3.3 GiB to 5.7 GiB as the runs reached certificate generation.
There is no new hierarchy to compare. HermiT with a 9 GiB heap also
timed out on both at 300 s.

An exploratory version used a threshold on the number of definitions.
The release checks the shape of the projection instead. In that trial
11 of 15 two-second samples on each input included ELBuild.build.
The next measurement should separate certificate joins from the cost
of testing names omitted by the restricted graph.

## Checks

A regression tests a collision, a predecessor requiring the excluded
source and a surviving unrelated name. The four random counts were
2691/309/0, 2698/302/0, 2793/200/7 and 2518/464/18. SHOQ gave 2610/390
and no disagreement. All 76 Python tests passed. Nine theorem audits
used only propext, Classical.choice and Quot.sound.
Both editions of lecture 13 and the notes compiled. On the two small
classification lists, 12 workers for the candidate and seven for the
parent, 308 stdout digests matched and 13 inputs timed out in both
at 180 s. Four had no cached JSON.

## Further trial

Adding [one object as a seed](../note/rejected/2027-01-01-singleton-seed.md)
after the certificate did not reach the first phase 1 marker on either
input in 200 seconds. The release omits this trial.
