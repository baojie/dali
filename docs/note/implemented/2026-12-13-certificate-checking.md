---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: starting the prototype reasoner
---

# Note: Check certificates, do not verify the reasoner

Status: implemented

Version: v0.1.0 (27064c1)

## Problem

An experiment in OWL reasoning in Lean needed answers that can be trusted without first proving a whole tableau procedure correct.

## Decision

Soundness lives in a small proved checker. An "unsatisfiable" answer carries a proof. A
"satisfiable" answer carries a finite model that a proved model checker evaluates. Termination and
completeness are not proved: the reasoner runs on fuel and may answer "unknown". See
[design.md](../../design.md), v0.1 ("The reasoner", "Lessons").

The same split carried every later feature: rule finders, model builders and heuristics are
unproved, and an error in them can cost an answer but not falsify one.

## Alternatives

| Alternative | Why not |
|---|---|
| Verify the whole reasoner (soundness, completeness, termination) | Several times the work of soundness (Hintikka sets, model construction, termination); an experiment does not need it from the start |
| `native_decide` for the example theorems | Would add the compiler to the trusted base; `decide` runs the reasoner in the kernel instead |

## Consequences

- Lean core only, no `sorry`; the main theorems use only the three standard axioms.
- Completeness and termination are still owed:
  [proposed note](../proposed/2026-12-13-completeness-and-termination.md).
- The guarantee covers the KB as given to Lean, not the readers that were added later.

## Sources

[design.md](../../design.md) v0.1; commit 27064c1. Written after the fact on 2026-12-25.
