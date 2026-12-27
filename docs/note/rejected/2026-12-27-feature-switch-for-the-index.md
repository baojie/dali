---
created: 2026-12-27 06:30 -0800
author: baojie
issue: -
context: the axiom index of v0.45.0 slowed DL 6817 by 18%; could a switch on features of the ontology avoid that?
---

# Note: a switch for the axiom index, driven by features of the ontology

Status: rejected: the best possible switch gains 1.2% over always using the index

Version: none (the measurement tools, `Dali/Profile.lean` and `DALI_OFF`, are kept)

## Problem

The axiom index (v0.45.0) takes 19% off the time of the 14 profiling tasks but made DL 6817 18% slower. A switch that
builds and uses the index only for ontologies where it pays would keep the gain and avoid the loss.

## Decision

Not adopted. Measured on 859 ORE 2015 ontologies, with and without the index in the same binary: where both
finish (467), the outputs are identical; of the 208 that take 1 s or more, 5 are more than 5% slower with the
index. Always on: 3992 s. A rule on the features: 3995 s. The best choice per task: 3945 s. Details:
[the measurement](../../2026-12-27-profile-guided-selection.md).

## Alternatives

| Alternative | Why not |
|---|---|
| Rule on the share of inclusions with a name on the left and the size | no better than always on (3995 s against 3992 s) |
| Learned selector | the upper bound, the best choice per task, is 1.2% better; nothing to learn |
| Do not keep the profile and `DALI_OFF` | kept: they are how the question was answered, and the next candidates (pre-model reuse, grouped tests) can use them |

## Consequences

The index stays on for every ontology. The DL 6817 slowdown of v0.45.0 does not show up as a pattern: it is one
ontology and a generic effect of live data in `Prep` (see `docs/2026-12-25-profile-ore.md`, step 13).

## Sources

`docs/2026-12-27-profile-guided-selection.md`; `scripts/onoff-run.sh`, `scripts/onoff-analysis.py`.
