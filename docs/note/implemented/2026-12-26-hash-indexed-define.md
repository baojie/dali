---
created: 2026-12-26 09:00 -0800
author: baojie
issue: -
context: splitting the sequential time of classification while measuring parallel tests
---

# Note: hash indexes for KB.define

Status: implemented

Version: 0.46.0

## Problem

`KB.define` takes 3.0 s on ore_ont_8864 and 1.3 s on ore_ont_2129 before the first test, all on one
thread. Three passes are quadratic: choosing the definitions, and two filters over the inclusions.

## Decision

`Dali/Define.lean`. The choice of definitions is a search that needs no proof, so a hash version is
`implemented_by` it. The two filters are one function `split`; `splitFast` uses indexes and
`split_eq_fast` (`@[csimp]`) proves it equal. The kernel and the theorem `KB.define_models` see the list
versions.

## Alternatives

| Alternative | Why not |
|---|---|
| Replace the list definitions by the hash ones | hash maps do not reduce well in kernel `decide`, and the proofs would have to reason about them |
| Run `define` in parallel | the work was wasted, not large |
| Leave it: most ontologies spend little time here | 3 s of 7 s on one profiled ontology |

## Consequences

`KB.define` takes 0.01 s on both ontologies; output is unchanged on 286 ORE 2015 ontologies. The cycle
test of the choice still walks the definitions once per candidate, quadratic on one long chain.

## Sources

`docs/summary/2026-12-26-define-index.md`. Written after the change.
