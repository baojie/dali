---
created: 2026-12-27 13:40 -0800
author: baojie
issue: -
context: roadmap L4, integrating the sliding window of parallel tests into the current classification
---

# Note: sliding window over the single satisfiability tests

Status: rejected: after group tests (v0.48.0) and the EL model (v0.49.0) the satisfiability phase is too short for the window to shorten the run

Version: none

## Problem

The 2026-12-26 experiment gave 3.7 to 5.4 times on the satisfiability phase with 8 threads. The roadmap (L4) planned to release it.

## Decision

Not released. Prototype measured on 11 ORE tasks: identical output, no wall-time gain, up to 2.5 times the CPU time.

## Alternatives

| Alternative | Why not |
|---|---|
| Window on single tests only (the prototype) | no gain once groups and the EL model remove most single tests |
| Parallel group tests | not tried; groups are few and each is one long search, so little to share |
| Window on the subsumption phase | open; wait for the phase accounting (L0) to show its share |

## Consequences

L4 stays open for the subsumption phase. Numbers: `docs/summary/2026-12-27-window-after-group-tests.md`.

## Sources

`docs/summary/2026-12-26-parallel-scaling.md`, the measurement above (written with it).
