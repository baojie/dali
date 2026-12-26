---
created: 2026-12-25 19:41 -0800
author: baojie
issue: -
context: ORE EL ontologies with few axioms that timed out (roadmap 1.5, cause 2b)
---

# Note: Pre-model reuse, ∃r.{o} as an edge, and assertions checked at their node

Status: implemented

Version: v0.38.0

## Problem

Small EL ontologies timed out. ore_ont_2453 has 801 axioms in the ORE metadata but 38,475
premises after reading, 415 individuals, and timed out at 180 s. Three costs added up:

- The TBox has 17 hasValue axioms (∃r.{o}), so the ABox cannot be set aside (v0.28.0 needs a
  TBox without nominals). Every satisfiability and subsumption test expanded the whole ABox again,
  about 2 s each.
- The ∃ rule built a new successor for ∃r.{o} and then merged it with the node of o. A merge
  rebuilds the view of the search and drops every per-node cache.
- `DifferentIndividuals` is read as n² pairwise axioms {a} ⊑ ¬{b}. The checker evaluated each of
  these over every node of a model of about 700 nodes; ∃r.{b} went through the general role test,
  and the node of a nominal was looked up in a list.

## Decision

- **`nomLink`** (`Dali/SHI.lean`): a new action. If ∃r.{o} is on i and {o} on j, add the edge
  i r j. `exec_sound` proves it from `NomOK` (o denotes one element, so the r-successor that
  satisfies {o} is the element of j). The ∃ rule and the link step use it when some live node
  has {o}, and otherwise create a node as before.
- **Pre-model reuse** (`KB.premodel`, `isSatFrom` in `Dali/SHI.lean`; `classifyCore` in
  `Dali/Classify.lean`): the consistency check keeps its final graph. A test of C then starts
  from that graph shifted by one node, with C and the GCIs at a fresh node 0. Only a model that
  `Graph.check` accepts is used; a clash, or no answer, proves nothing and the test is run from
  scratch as before. Subsumption tests use it through C ⊓ ¬D (`KB.sub_iff`). It is on only when
  the TBox has at least 16 nominals and the ABox cannot be set aside, so the random tests never
  take this path.
- **Assertions in the checker** (`Dali/Graph.lean`): for a GCI {a} ⊑ C the checker evaluates C at
  the node of a only (`gciAtL`). ∃r.{b} there is one edge test and ¬{b} one comparison
  (`holdsAtL`). `check` splits the GCIs into these and the rest (`checkGCIs_split`). Compiled code
  finds the node of a nominal in a hash map (`assertsFast`); the kernel sees the list lookup
  (`assertsRef`), and `@[csimp] assertsRef_eq_assertsFast` proves them equal, so `check_eq` and
  `check_sound` hold as before. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Alternatives

| Alternative | Why not |
|---|---|
| Read DifferentIndividuals as one native constraint instead of n² axioms | A change to the KB, the semantics, the checker and every proof over GCIs; the cost of the n² axioms is now mostly in the reader and the search, not the checker. Still open. |
| Use node 0 of the pre-model for C, without shifting | Node 0 carries the choices made for ⊤ in the consistency check; adding C there may clash with a choice that a fresh node would not have made, and the fallback would rerun more often. Not measured. |
| Prove the hash-map path directly instead of `@[csimp]` | Would make `Std.HashMap` reachable by kernel `decide`; the repository keeps kernel paths on plain lists. |
| EL saturation first (roadmap) | Does not address ABoxes with nominals in the TBox, which were the small EL timeouts. Still planned. |
| Join TBox models to the ABox model (tried in v0.28.0) | Checking a union of many models costs more than it saves (roadmap 1.5, 2a). |

## Consequences

- ore_ont_2453 (one run): 180 s timeout before; with pre-model reuse and `nomLink`, still a
  timeout; checking each assertion at its node, 175 s; ∃r.{b} as one edge test, 33 s; the hash
  map, 21 s (58 satisfiability and 85
  subsumption tests, 108 answers from the pre-model, 0 unknown).
- ORE up to 10,000 axioms, 300 s, 4 in parallel: EL 150 to 153 and DL 116 to 127 against v0.35.0,
  no different answer, no ontology lost. These numbers also contain v0.36.0 (adjacency rows in the
  checker); see the summary for how much each part gives.
- ore_ont_1481 (1,063 individuals, 267,925 premises) still times out at 600 s. Its profile has no
  single hot spot left (supStep, `Concept` equality, `Define.covered`, adjacency filters).
- The random tests print the same counts; DL'98, DIG, KRSS, Liebig, WebOnt, OWL 2 RDF/XML and
  misc as before.

## Sources

- Summary: `docs/summary/2026-12-25-premodel-reuse.md`.
- Roadmap: `docs/2026-12-24-roadmap.md`, item 1.5, cause 2b.
- Idea: Konclude's pre-model reuse (Steigmiller, Liebig, Glimm), ideas only.
