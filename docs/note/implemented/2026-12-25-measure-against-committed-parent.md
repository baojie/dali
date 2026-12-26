---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: two measurement errors during the optimization rounds
---

# Note: Timing comparisons: committed parent as baseline, load-independent measures

Status: implemented

## Problem

Two wrong conclusions came from measurement, not from the code.
The v0.32.0 speedup was measured on a binary built before the kernel fix, so it overstated the release (13.2 s reported as 7.1 s), and the next change then looked slower and was recorded as a negative result.
On a loaded machine, the same binary varied by 70% in wall time, and a delta-debugging run with an 8 s "slow" threshold reduced ore_ont_541 to a core that ran in 2.85 s when idle.

## Decision

Compare against a binary built from the committed parent. On shared machines read only large gaps in user CPU time, and use instruction counts (`perf stat`) for small ones. Repeat delta debugging with a threshold well above the noise (20 s was used).

## Alternatives

| Alternative | Why not |
|---|---|
| Wall time on a loaded machine | varies too much to rank versions |
| A baseline binary left from an earlier experiment | this caused the v0.32.0 error |

## Consequences

- The wrong negative result was removed from the profile document and the changelog was corrected in v0.32.1.
- Timings in `docs/2026-12-25-profile-ore.md` steps 1 to 3 were taken under load; small differences there are not reliable.

## Sources

`docs/2026-12-25-profile-ore.md` step 3b, CHANGELOG 0.32.1, commits 72345a6, 2b0c469, agent session logs. Written after the fact on 2026-12-25.
