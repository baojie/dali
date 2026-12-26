---
created: 2026-12-25 22:25 -0800
author: baojie
issue: -
context: ORE EL ontologies with large ABoxes that still timed out after v0.38.0
---

# Note: DifferentIndividuals as binary digits on fresh names

Status: implemented

Version: v0.41.0

## Problem

The readers expanded `DifferentIndividuals(a1 … an)` and `owl:AllDifferent` into n(n−1)/2 axioms
{ai} ⊑ ¬{aj}. ore_ont_1481 lists 1,063 individuals as different: 266,085 of its 267,925 premises.
Each node of an individual then carried about a thousand negated nominals through the search and
the checker. It timed out at 600 s; with those axioms dropped (a timing test only, the answers may
change), it classifies in 101 s.

## Decision

`distinct` in `scripts/owl.py`, used by both readers. For 16 members or more, none repeated, member i
gets the binary digits of i on ⌈log₂ n⌉ fresh names: {ai} ⊑ Bj when digit j of i is 1, {ai} ⊑ ¬Bj
when it is 0. Two members with the same element would need a digit both ways, so the axioms entail
that the members are different. Any model of the rest with different members becomes a model of the
new axioms by reading Bj as the members whose digit j is 1, so the result is a conservative extension
and the answers about the original names are the same. The fresh names contain spaces (no IRI can
clash with them), and `scripts/ore.py` leaves names with spaces out of the classified names, as
`scripts/dali.py` already did. Smaller groups and groups with a repeated member keep the pairs. No
Lean code changes.

## Alternatives

| Alternative | Why not |
|---|---|
| A native "all different" constraint in the KB | Changes `KB.Models` and every proof that takes it apart, the search (a clash when two such nominals meet) and the checker. The reader encoding gets most of the gain with no proof change. Still possible if the n log n labels show up in profiles. |
| Unary or one-hot encoding (n fresh names, one per member) | Still n labels per individual node when disjointness among them is written as pairs, or n² disjointness axioms again. |
| Keep the pairs and make the search skip ¬{b} labels lazily | Needs a search change and leaves the reader output at n² axioms (reading, JSON, preprocessing all pay). |
| Encode every group, also small ones | Changes the input of the existing suites for no measured gain; 16 keeps them as they were (for n = 8 it is 24 axioms against 28). |

## Consequences

- ore_ont_1481: 267,925 premises to 9,140; timeout at 600 s to 139 s, the same hierarchy as ELK.
- ore_ont_2453: 38,475 premises to 3,275; 22.6 s to 24.8 s (one run each, other runs alongside):
  after v0.38.0 its time is not in the pairs.
- ORE up to 10,000 axioms: EL 153 to 154 (+1481), DL 127; no different answer, none lost. Suites
  unchanged.
- The fresh names appear in labels and in models printed with `"show": true`.

## Sources

- Summary: `docs/summary/2026-12-25-distinct-binary-digits.md`.
- Same argument as `drop_trivial_top` (v0.35.0, `docs/note/implemented/2026-12-25-readers-drop-trivial-top-axioms.md`).
