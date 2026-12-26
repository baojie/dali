---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: listed as open since the first prototype
---

# Note: Prove termination and completeness

Status: proposed

Version: none

## Problem

The reasoner runs on fuel. It can answer "unknown" on inputs that a complete procedure would decide, and nothing shows that it always produces an answer.

## Plan

Prove that the tableau (including the NN rule) terminates and is complete, then remove the fuel and
the "unknown" answer. No proof design has been worked out. It stands last on the roadmap in
[design.md](../../design.md) ("Roadmap" and "Known limitations").

## Alternatives

| Alternative | Why not |
|---|---|
| Keep certificate checking only | Current state: sound, but incomplete |
| Prove completeness from the start | Too expensive for the prototype; see [certificate checking](../implemented/2026-12-13-certificate-checking.md) |

## Acceptance

No fuel bound in the public interface and no "unknown" verdict on supported input, with the same
axiom set as today.

## Risks

Judged the largest item on the list. Some satisfiable SHIQ/SHOIQ inputs have only infinite models,
so completeness also needs a certificate other than a finite model.

## Sources

[design.md](../../design.md), "Roadmap"; CHANGELOG 0.1.0 and 0.5.0. Written after the fact on 2026-12-25.
