---
created: 2026-12-28 09:00 -0800
author: baojie
issue: -
context: roadmap 3.6, DL ontologies above 10,000 axioms
---

# Note: preparation in linear time

Status: implemented

Version: v0.59.0

## Problem

With traces at the phase boundaries, an ontology with 72,000 individuals spent 84 s between reading
and classification, and 99 % of the samples were in `List.eraseDups`, comparing strings. `KB.nomsWith`
removes duplicate nominals from a list that grows with the ABox, `CG.init` reads nominal i with
`getD i`, which walks the list, and `KB.absorb` removes duplicate items the same way.

## Decision

`dedupH` removes duplicates with a hash set, in order of first occurrence, and `dedupH_eq` proves it
equal to `List.eraseDups`. `KB.nomsWith`, `KB.absorb` and `CG.init` keep their definitions, which the
kernel proofs reduce; `@[csimp]` theorems make the compiler use the fast versions. Nothing unproved
enters.

## Alternatives

| Alternative | Why not |
|---|---|
| Change the definitions to use hash sets | the kernel does not reduce hash maps; proofs that run the reasoner would get stuck |
| `@[implemented_by]` | unproved code under `CG.init`, on which refutations rest |

## Consequences

Preparation of that ontology takes under 1 s. Of the 119 DL timeouts above 10,000 axioms (full track
v0.52.0), five more classify at 200 s beside v0.58.2, and the time over those both solve drops from
774 s to 46 s (that total also includes the other changes of v0.59.0). `CG.init` still collects the
nominals of the whole knowledge base at every test.

## Sources

`docs/summary/2026-12-28-dl-large-first-cycle.md`.
