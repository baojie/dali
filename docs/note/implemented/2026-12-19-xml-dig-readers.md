---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: stage 1 of the test-suite plan
---

# Note: Small unverified XML and DIG readers with round-trip checks

Status: implemented

Version: v0.8.0 (f9537b0)

## Problem

The DIG tests are XML. Readers are outside the proofs, so a translation error would show only as a disagreement.

## Decision

A minimal XML fragment reader and a DIG 1.1 reader with printers. Every supported input is printed,
reread and compared before reasoning. Unsupported constructs fail by name. See [design.md](../../design.md), v0.8.

## Alternatives

| Alternative | Why not |
|---|---|
| Support DTDs and namespaces | Outside the stage's XML subset; one DIG fixture is reported unsupported |
| Prove the readers | Certificates hold for the KB as read; see the plan's principles |

## Consequences

- DIG `subsumes` lists the superclass first; the runner swaps the arguments.
- The round trip does not prove that the translation implements DIG semantics.

## Sources

[design.md](../../design.md) v0.8; CHANGELOG 0.8.0. Written after the fact on 2026-12-25.
