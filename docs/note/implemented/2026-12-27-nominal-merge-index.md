---
created: 2026-12-27 06:30 -0800
author: baojie
issue: -
context: roadmap 3.6 (L1), the pre-model search of the SWEET modules (ore_ont_960)
---

# Note: the nominals of a graph in one pass, for the merge rule

Status: implemented

Version: v0.51.0

## Problem

The pre-model of ore_ont_960 (1,156 to 1,480 nodes, 206 nominal merges) takes about 41 s of a 167 s run.
After the rejected changes of `note/rejected/2026-12-27-finder-memoization.md`, a profile of the
patched build showed 22 % of the run in one place that memoization had not touched: the rule that merges
two nodes carrying the same nominal. At every step where a nominal may occur at two nodes (`twice`), it
went through every live node i, every nominal {o} in its label, and for each of them through all nodes j
asking whether {o} is in the label of j: nodes² × nominals per step.

## Decision

With memoization on, one pass over the live nodes' labels builds a map from each nominal to its live
nodes in increasing order; the rule then takes, for the first node i and its first nominal {o}, the
first node of {o} other than i. That is the same pair as before, so the search makes the same steps and
the outputs are byte-equal. Without memoization (proofs that run the reasoner in the kernel, which does
not reduce hash maps) the rule is the old list version.

Search code only; nothing new to prove.

## Alternatives

| Option | Why not |
|---|---|
| Keep the map in `FState` across steps | The map is rebuilt only at steps where `twice` holds, and one pass is cheap next to the old rule; not needed yet |
| Memoize the ≤, ∃/≥ and NN rules, pending neighbors, hash sets for labels, ∀r.⊥ as false | Measured, no gain (`note/rejected/2026-12-27-finder-memoization.md`) |
| A resume point for ∀ along the edges of a node; keeping rule caches across merges; the role closure of an edge once per edge | Measured on top of this change: pre-model 33.2 s, 33.8 s and 33.0 s against 33.2 s; not kept |

## Consequences

- ore_ont_960, side by side with v0.50.0 on the same server: pre-model 41.9 s to 34.0 s, whole run
  167 s to 160 s, byte-equal output.
- Random-test counts and every conformance suite as before.

## Sources

- perf with DWARF call graphs on the pre-model phase of ore_ont_960, and the C code of the specialized
  functions (`findAwake_spec_43_65`, which filters the nodes and tests label membership).
