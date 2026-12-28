---
created: 2026-12-28 09:00 -0800
author: baojie
issue: -
context: ABox abstraction
---

# Note: the full model check for unfolded models

Status: rejected: not faster than the local check, and one ontology got much slower

Version: none

## Problem

In an unfolded model an anonymous successor shared by all individuals of a type has tens of thousands
of predecessors. `checkLocal` evaluates concepts node by node and scans such a hub once per visit.

## Decision

`Graph.check`, which computes each subconcept once for the whole graph, was tried instead and dropped:
it costs about subconcepts times edges. ore_ont_7914 passed the local check after 125 s and did not
pass the full one within 200 s; ore_ont_10125 took 13.8 s against 5.9 s.

## Alternatives

| Alternative | Why not |
|---|---|
| Memoized local evaluation, or role-indexed extensions | not tried |
| Prove that unfolding preserves truth and check only the small model | not tried; `../proposed/2026-12-28-check-through-bisimulation.md` |

## Consequences

The local check stays.

## Sources

Traces of the trial on the 40 ontologies with large ABoxes.
