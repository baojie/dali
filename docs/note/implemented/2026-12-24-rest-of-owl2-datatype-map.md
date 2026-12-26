---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Completing OWL 2 DL language features
---

# Note: patterns decided by Brzozowski derivatives in Lean, other datatypes reduced to atoms and facets

Status: implemented

Version: 0.26.0, a8de6e6

## Problem

String subtypes, length and pattern facets, language ranges, binary and URI types and datatype
definitions were unsupported.

## Decision

`Dali/Regex.lean` defines matching by derivatives and proves the emptiness check
(`Re.isEmpty_sound`). The atom `pat` keeps its expression as a short text parsed when needed.
XSD regular expressions are translated by `scripts/xsdregex.py`. See [design.md](../../design.md),
"The rest of the OWL 2 datatype map".

## Alternatives

| Alternative | Why not |
|---|---|
| A field of type `Re` in `DAtom` | Made concept comparison, the hottest function, 45% slower on wine. |
| owl:topDataProperty in the same round | No W3C test uses it and it needs its own proofs; [still proposed](../proposed/2026-12-24-top-data-property.md). |

## Consequences

WebOnt 181 (from 175), Extracredit 21 (from 15), no wrong answer. The trusted part grows by the
definition of matching only; the XSD translation is in the unverified reader. xsd:duration and other
types outside the OWL 2 map stay unsupported.

## Sources

Commit a8de6e6, CHANGELOG 0.26.0, design.md, and the agent session record. Written after the fact on 2026-12-25.
