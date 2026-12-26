---
created: 2026-12-26 04:00 -0800
author: baojie
issue: -
context: roadmap 3.5 item 2 (range absorption); profiling ore_ont_960 showed another cost first
---

# Note: assertions evaluated through the adjacency rows

Status: implemented

Version: v0.44.0

## Problem

Seventeen of the 32 DL timeouts up to 10,000 axioms are variants of one ontology family (SWEET) with
500 to 700 range axioms, so range absorption (roadmap 3.5, item 2) looked promising. A profile of
ore_ont_960 found a different cost first: `Graph.roleB` took 21 % of the time. It was called by the
checker's test of assertions {a} ⊑ C (`assertsFast`), which evaluates C at the node of a with `holds`.
For ∃r.C, `holds` visits every node and, for each, every edge of the graph.

## Decision

`holdsRow g rows` is `holds` at one node with ∃, ∀, ≥, ≤ and self read from the adjacency rows
(`exRow`, `allRow`, `related`). `gciAtRow` is `gciAtL` with ∃r.{b} as one `related` lookup and the rest
through `holdsRow`. `assertsFast` builds the rows once and uses `gciAtRow`. `holdsRow_eq` proves
`holdsRow g (adjacency R g) = holds R g`, and the existing `@[csimp] assertsRef_eq_assertsFast` now
needs that lemma; the kernel still evaluates `assertsRef`.

## Alternatives

| Option | Why not |
|---|---|
| Range absorption first, as planned | The profile showed the checker cost first; ranges are already absorbed as domain items on r, so the saving is one ∀ label and one rule step per edge |
| Evaluate assertions with `extensionW` tables | Tables for a whole graph per assertion concept; most assertions are needed at one node |
| Pass the rows from `indexedCheck` into `assertsRef` | Changes the signature that `check_eq` uses; building the rows twice costs little next to the evaluation |
| Speed up `roleB` itself | It is the kernel's definition; changing it touches every proof that unfolds it |

## Consequences

- ore_ont_1481 65 s to 59 s; ore_ont_2453 20 s to 17 s; ORE up to 10,000 axioms EL 158 (+2).
- ore_ont_960 still takes 6,586 s alone (2,985 tests, about 2.2 s each). It needs a 22-fold gain, which
  neither this change nor range absorption gives; the cost is per test, spread over the search.
- The adjacency rows are built twice per check of a large graph (indexed check and assertions).

## Sources

- Profile of ore_ont_960 with frame pointers (`perf record --call-graph fp`).
- The pattern of v0.32.1, v0.38.0 and v0.42.0: a reference definition for the kernel, a fast one for
  compiled code, and a `@[csimp]` equation.
