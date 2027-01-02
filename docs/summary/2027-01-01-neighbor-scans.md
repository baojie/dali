# D5a on ORE 2015

## Where the time went

Build daliowl from 7f51e34 with Lean 4.36.0 on a shared 64-core CPU
server. Feed the cached ore.task classification JSON on stdin with
DALI_ON=trace, one Lean thread and a 12 GiB scope without swap. Start
under GDB, interrupt every two seconds and collect thread apply all bt 32.
Count samples containing the named frame, including callees.

All 15 samples on 11207 were in searchLearn while processing 1,583 types.
Fourteen included findAwake, seven its nominal link scan (specialization
22 in this build), three scanC and two refresh. For 14556 take 55 stops
from launch. Of 42 after the negative EL model marker, 35 contained
findAwake, including 21 with refresh. For 3658 and 4572, findAwake
appeared in 14 and 10 of 15 respectively, with refresh in five each.

## Time to the first type search result

Launch one pair per input with both binaries running concurrently, outside
GDB. Timestamp stderr at the first type model or unknown. Times include
reading and preparation. A single observation per build under varying
load, with other jobs running.

| ORE | v0.65.0 seconds | v0.66.0 seconds | Both reported |
|---|---:|---:|---|
| 11207 | 185.333 | 78.558 | unknown |
| 14556 | 16.956 | 9.118 | 862 nodes |
| 3658 | 122.701 | 68.536 | unknown |
| 4572 | 24.028 | 19.669 | unknown |
| 4510 | 20.193 | 14.985 | 841 nodes |

Separate full classification runs with the same limits timed out at 200 s
on all five and on 10127, 12901 and 15725 in both builds. No new answer.
On 14556 the proposal was unfolded but the classifier went on to the
original assertions. The [search changes](../note/implemented/2027-01-01-neighbor-scans.md)
do not repair that proposal. Next try closing the assertions directly.
An exploratory build that inadvertently bypassed the nominal link action
was discarded before validation.

## Regression

The four random counts stayed at 2691/309/0, 2698/302/0, 2793/200/7
and 2518/464/18. SHOQ gave 2610/390 with zero disagreements. All 76
Python tests passed. Nine axiom audits including run_sound,
Graph.check_sound, Graph.checkLocal_sound, ELCert.check_sound and
four example theorems used only propext, Classical.choice and Quot.sound.

On the EL and DL classification orders up to 10,000 logical axioms, run
seven workers per build at 180 seconds. Of 325 distinct inputs, four
lacked cached JSON. Both builds returned identical stdout digests on
308 and timed out on the same 13. This compares the two builds only.
Both course editions and both lecture 5 decks compiled.
