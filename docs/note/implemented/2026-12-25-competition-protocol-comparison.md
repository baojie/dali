---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: comparing Dali with published reasoner results
---

# Note: Compare under the ORE 2015 competition protocol, with baselines on the same machine

Status: implemented

Version: v0.35.1 (f681390)

## Problem

The development subset (up to 10,000 axioms, 300 s, `dl` track) cannot be read against published tables. No ORE-style competition took place after 2015.

## Decision

Run all 298 EL and 306 `pure_dl` ontologies at 180 s and 10 GB, and run HermiT and ELK on the same machine to show the hardware factor.
`scripts/ore.py run` records a memory-limit kill as `memout` and other crashes as `error` and goes on.

## Alternatives

| Alternative | Why not |
|---|---|
| The development `dl` track (315 ontologies) | the competition's DL track is `pure_dl` |
| Compare with published numbers only | the hardware differs by years |
| Compare with the self-reported figures of other verified or proof-backed reasoners | their timeouts, memory limits and ontology sets differ from each other and from the competition |

## Consequences

- Dali solves 184 EL and 89 DL with no different answer; HermiT 272 and 248, ELK 298.
- The first two full runs stopped after some dozens of ontologies on the first memory kill; the runner cannot resume, so both were restarted.
- Regressions still use the subset up to 10,000 axioms.

## Sources

`docs/2026-12-25-performance-comparison.md`, `docs/2026-12-25-benchmark-survey.md`, commit f681390, agent session logs. Written after the fact on 2026-12-25.
