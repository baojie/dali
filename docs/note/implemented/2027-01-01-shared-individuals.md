---
created: 2027-01-01 22:43 -0800
issue: 2569
context: Roadmap §3.6, large assertion sets
---

# Share individuals before unfolding

Status: implemented

Version: v0.67.0

## Problem

Twelve type searches and three checks of unfolded graphs exceeded the
classification budget. Ten thousand assertions can repeat the same few
patterns. Naming different individuals does not force them to be distinct.

## Decision

Before grouping, try one object carrying every class and a loop for each
object role found in the inclusions and definitions. An unlisted nominal
denotes node zero. Attach individual literal values separately. Stop this
attempt above 4,096 values to bound the speculative check.

If this fails, group individuals as before. For EL inclusions on the
representatives, try saturation with inverse edges and map each original
name to its representative's node. Otherwise try the existing tableau
and unfolding. All paths now package the positive size and the proof
from Graph.checkLocal_sound in Abstract.Witness. The TBox seed still
needs its own check. No checker rule changed.

## Alternatives

| Alternative | Why not |
|---|---|
| Use just one object everywhere | Disjoint classes prevent this on 3914. |
| Always unfold | Copying edges can violate functionality or leave transitive paths incomplete. |
| Infer consistency from a model of the representatives | The key omits actual data values and endpoint identities. |

## Consequences

A failed guess adds work before the old search. A literal key collision
may invalidate a proposal. Only the original assertions decide acceptance.

## Sources

[Measurements](../../summary/2027-01-01-shared-individuals.md)
