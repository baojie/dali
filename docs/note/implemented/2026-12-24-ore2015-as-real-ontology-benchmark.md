---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: choosing what to do after v0.27.0
---

# Note: ORE 2015 classification as the real-ontology benchmark

Status: implemented

Version: v0.28.0 (3be774c)

## Problem

Dali had only conformance suites. Other verified or proof-backed reasoners report classification of real ontologies, so there was nothing to compare with and no workload to profile.

## Decision

Do real-ontology evaluation before roadmap items 2 to 5, and let its profiles order the optimizations.
`scripts/fetch-ore2015.sh` fetches the corpus (CC BY-NC-ND, never vendored), `daliowl` classifies a list of names,
`scripts/ore.py` compares with HermiT or ELK through `scripts/Reference.java` (OWL API from ROBOT's jar).
The first baseline took only the EL and DL tracks up to 10,000 axioms (about 165 each) with 300 s.
The reference is another reasoner, not ground truth: a difference is investigated, not counted as a Dali error.

## Alternatives

| Alternative | Why not |
|---|---|
| Optimize first from the conformance suites (items 2 to 5) | no real workload to say which optimization matters |
| Use published reference answers | the corpus archive has none; the reference is computed by running HermiT and ELK |
| Full tracks from the start | sizes reach millions of axioms; left to a later round (done in v0.35.1) |

## Consequences

- The first trial showed differences that were a runner bug: classes declared but used in no axiom were not collected. `ore.task` now adds declared classes.
- Baseline before the ABox split: EL 144 same and 21 timeouts; DL 101 same, 59 timeouts, 4 unsupported, 1 partial; no different answer.
- Three causes of slowness set the plan: the ABox expanded in every test, TBoxes with nominals, single hard tests.
- Dali does not check the OWL 2 global restrictions (role regularity, simple roles). Every answer still carries a certificate, so such input can end in unknown, not in a wrong answer.

## Sources

`docs/2026-12-24-roadmap.md` item 1.5, `docs/design.md` (v0.28.0), commit 3be774c, agent session logs. Written after the fact on 2026-12-25.
