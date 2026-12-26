---
created: 2026-12-26 06:58 -0800
author: baojie
issue: -
context: perf on EL 2129 showed mayHoldS at 15 percent; the roadmap item "prepared knowledge base for relevantSet"
---

# Note: axioms indexed by the name they need

Status: implemented

Version: v0.45.0

## Problem

Two places asked, for every candidate graph, which axioms of a large knowledge base the graph can touch:
the checker's `relevantSet` (inclusions and definitions that may hold somewhere) and `fixDefs` (which
definitions can add a name). Both scanned all axioms with `mayHoldS`, and `fixDefs` filtered all definitions
again for every node. On EL ontologies with thousands of definitions this was 15 to 20 percent of the time.

## Decision

`Dali/Index.lean`. `AxIdx` groups items by an optional name; `guardOf c` is a name that must label a node for
`c` to hold anywhere (`mayHoldS_guard`). `RelIdx K` carries the groups of the inclusions (left side a single
name: returned as they are; the rest: filtered by `mayHoldS`) and of the definitions, with the proofs
`gciCover` and `defCover` that no axiom a graph can make relevant is missed. `checkIdx K ix g` is `Graph.check`
on the candidates and `checkIdx_sound` gives `Graph.check K g = true` from it, using `holds_of_mayHold`: an
axiom outside the candidates holds at every node. `Prep K` holds `rel` and `dix`; `Graph.verdictI`,
`CModel.ofI?` and `fixDefsI` use them. `fixDefsI` is not in the checker: it sorts the live definitions into
their original order, so the graph is the same.

## Alternatives

| Alternative | Why not |
|---|---|
| A prepared knowledge base with the index as a proof-carrying field of `KB` | Every `{ K with gcis := … }` in the code would have to rebuild or reprove it; `Prep K` already travels with the search |
| Prove `checkIdx = check` (equality) | Only the direction "true implies true" is used, and it needs coverage but not that the candidates are a subset of the axioms |
| Always walk the labels of the graph | Slower than a scan when the graph has more names than the index has keys; `keyedCands` walks the smaller side |
| Filter the candidates again with `mayHoldS` everywhere | Doubled the hash lookups for single-name left sides, which are returned unfiltered |

## Consequences

User CPU over the 14 profiling tasks 85.2 s to 69.1 s (minimum of three runs, against a parent build), EL 8864
15.8 s to 7.3 s, EL 2129 6.4 s to 3.7 s; outputs identical, `dalitest` printing the same counts. DL 6817 is
18 percent slower (6.0 s to 7.1 s). The cause is not in the new code: a parent build with one unrelated array of
the same size in `Prep` is as slow (7.55 s). Not explained further. Kept, since the series total improves
and the effect is on one ontology. `Graph.lean` and the theorem `check_sound` are unchanged. The kernel keeps the plain definitions of `Graph.verdictI` and `CModel.ofI?` (`implemented_by` replaces them in compiled code): with the index in the kernel's way `Kin.lean` did not build.

## Sources

`docs/2026-12-25-profile-ore.md` step 13. Written after the fact, the same day.
