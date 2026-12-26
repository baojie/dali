---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Three Approved tasks left: wine twice and WebOnt 661
---

# Note: learn conflicts, check every learned one, and find conflicts earlier

Status: implemented

Version: 0.24.0, d3cc516

## Problem

Conflicts in wine repeated with other choices in between. Traces showed that learning alone would
not do: the conflicts were small but were found about 1,000 steps after the choice that caused them.

## Decision

`searchLearn` walks back from a closed branch and keeps what the refutation used (a `NoGood`);
later graphs that contain it close with the step `known`. `TB.learn` replays each learned
refutation on its own graph, and `TB.learn_sound` keeps `TB.Sound`. Earlier conflicts, sleeping
individuals and new blocking come with it. See [design.md](../../design.md), "Learning from
conflicts", and the [blocking note](2026-12-22-anywhere-blocking-without-inverses.md).

## Alternatives

| Alternative | Why not |
|---|---|
| Keep dependency labels | The backward analysis is more precise and cheap while the search moves forward. |
| Trust the learned conflicts | Against the rule that soundness lives in the checker. A conflict whose replay fails becomes unusable, and `runLearn` falls back to the older search. |
| Learning alone | Did not solve wine, as above. |

## Consequences

Approved 350 of 350, Liebig 31, Galen about 8 s, wine about 11 s. Before release, profiling showed
a lookup table that the compiler had eta-expanded and rebuilt at every lookup; computing it as data
first took wine from 12.5 s to 8.7 s. wine stays near the 15 s budget on a loaded machine.
One random case became unknown (model of 111 nodes, needs more fuel than the test gives).

## Sources

Commit d3cc516, CHANGELOG 0.24.0, design.md, and the agent session record. Written after the fact on 2026-12-25.
