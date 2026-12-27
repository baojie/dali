---
created: 2026-12-27 12:00 -0800
author: baojie
issue: -
context: literature question on GPU speedups of branching search in other fields, asked while finishing the profile-guided selection work
---

# Note: GPU-assisted model search with a CPU checker

Status: proposed

Version: none

## Problem

Dali's time on hard ontologies goes into search (branching over disjunctions, choose and merge, many satisfiability tests).
GPU literature for branch-heavy search exists in other fields (see `docs/2026-12-25-gpu-literature.md` §3) but none for tableaux.

## Plan

Keep the shape that the SAT hybrids use: an untrusted accelerator proposes, the trusted checker disposes.

1. A worker proposes candidate models (or an ordering of tests) for a batch of independent subsumption tests; the CPU search is the fallback.
2. Every answer still passes `Graph.check` or the proof checker, so nothing in the trusted base changes.
3. Start only after the CPU-side batching of tests (several cores, item 1 of the literature note) has been measured; the GPU version needs
   the same batch interface.

## Alternatives

| Alternative | Why not |
|---|---|
| Move the tableau branching to the GPU | nodes are large pointer-heavy graphs with divergent rules; the literature gain needs uniform nodes |
| GPU proof checker | none found in the literature, and the checks are cheap on a CPU |

## Acceptance

A batch of tests on a profiled ORE ontology runs faster than the CPU batch on the same machine, with identical outputs.

## Risks

Transfer cost larger than the work (models have thousands of nodes at most); no uniform kernel for a test; result is conjecture until measured.

## Sources

`docs/2026-12-25-gpu-literature.md` §3 and §6; web searches of 2026-12-27 (snippets only, not read in full).
