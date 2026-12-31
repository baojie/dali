---
created: 2026-12-31 14:18 -0800
author: project maintainers
issue: -
context: Classification stalls in transitive edge saturation
---

# Separating models for existential inclusions

Status: implemented

Version: v0.65.0

## Problem

The ORE inputs 8737 and 16744 have millions of inclusions but each
has the same form, A ⊑ ∃r.B. Saturation spends the classification
budget propagating edges of the symmetric, transitive role.

On 14742, after a successful assertion split, 75,144 atomic inclusions
and 44,414 existentials over a transitive inverse pair remain. The
digit groups alone would separate names related by atomic inclusions.

## Decision

In `Dali/Classify.lean`, try a graph before saturation only when
there are no definitions and all inclusions have this form with one
role and atomic A and B. Group the requested names by each base-32
digit of their array offsets. Add an empty node first and a common
witness last. The latter carries all requested names. Make r total
on ordered pairs, including loops.

Only `Graph.checkLocal_sound` applied to a successful whole-KB check
admits the graph. Every name is then satisfiable. For distinct names
a differing digit gives a node for each direction of non-inclusion.
The empty node refutes top below any name. Thus no nontrivial positive
inclusion between distinct names needs an EL certificate. Keep the
usual candidate refinement, bottom test and proof path for top.
If any check fails, keep both normal model construction and ELBuild.

For a distinct inverse pair with transitivity, allow atomic inclusions
too. Filter the indexed axioms in `ELBuild.ctxOf` after numbering.
This keeps every axiom reference valid in the original KB. Label one
node per name with its derived atomic superclasses, including itself.
Add an empty node and two all-label nodes u and v. Insert u → x and
x → v for every x. Every two-step path starts at u or ends at v, so
its shortcut is present. The inverse relation has the same property.
The original graph checker tests all role conditions. Only the checked
certificate supplies positive atomic answers. If the graph fails,
discard the filtered derivation and use ordinary classification.

## Alternatives

| Alternative | Why not |
|---|---|
| One node per name with a total relation | The edge list alone grows quadratically in the name count. |
| A common witness alone | It leaves every named superclass possible. |
| Drop transitive edges | A graph missing required edges can fail the original role axioms. |
| Renumber the atomic subset | The proof checker would read a different axiom at the same index. |

## Consequences

Base 32 trades a larger graph for smaller initial candidate groups.
The second partition can still scan a quadratic number of entries.
The common witness comes last so the first partition has already
narrowed the rows when refinement reaches it. No claim of optimal
radix or general EL speedup follows.

## Sources

[Previous profiles](../../summary/2026-12-31-blocking-refresh.md)
and [paired measurements](../../summary/2026-12-31-compact-existentials.md).
