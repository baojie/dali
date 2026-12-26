---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Stage 5: measuring OWL 2 feature work
---

# Note: run the W3C OWL 2 tests through two independent readers

Status: implemented

Version: 0.12.0, 85683f3

## Problem

The remaining SROIQ and datatype features needed a yardstick that says which tasks each version
gains or loses, and that can catch a reader bug as well as a reasoner bug.

## Decision

`scripts/fetch-owl2.sh` (pinned checksum, not vendored) and `scripts/stage5.sh` run the Direct
Semantics, species DL reasoning tasks of the frozen corpus: 350 Approved and 31 Extracredit, with
9 Proposed and 21 without a status reported separately. A task goes through RDF/XML and, where
present, functional syntax (a new reader, `scripts/functional.py`). A wrong answer from either
reader fails the run. The budget is 15 seconds per test.

## Alternatives

| Alternative | Why not |
|---|---|
| Only the RDF/XML path | The second reader cross-checks the translation. |
| One total over all statuses | Approved, Extracredit, Proposed and unlabeled tests have different authority and are reported apart. |

## Consequences

First result: Approved 200 of 350, Extracredit 6 of 31, no wrong answer; most misses were
unsupported datatypes. Later rows: [summary of stage 5](../../summary/2026-12-25-stage5-owl2-features.md).
Timing near 15 s depends on machine load, so single-test changes there need a repeat run.

## Sources

Commit 85683f3, CHANGELOG 0.12.0, design.md, "OWL 2 conformance tests". Written after the fact on 2026-12-25.
