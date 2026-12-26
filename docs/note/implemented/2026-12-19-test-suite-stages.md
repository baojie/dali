---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: planning how to take on the standard test suites
---

# Note: Take on the standard test suites in stages, with one acceptance rule

Status: implemented

Version: 1de7751, 27d6090; stage 4 criterion changed in c960d10

## Problem

The only external evidence was DL'98. Pellet's test data and the W3C suites need different readers and features.

## Decision

[The plan](../../2026-12-19-test-suite-plan.md): no wrong answers; unsupported input is named, never
guessed; test data is fetched; one minor version per stage. Order: KRSS and DIG, backjumping, OWL 1
over RDF/XML, real ontologies, OWL 2.

Stage 4 was first "done" only when the small ontologies passed. Seven of nine modularity inputs
need language features of stage 5 (mostly data properties), so the criterion was changed: release
the performance work, report every input, keep the unsupported ones in the suite and rerun them
later. Full acceptance stayed open.

## Alternatives

| Alternative | Why not |
|---|---|
| Functional syntax as the main OWL 2 input (first draft) | The plan found RDF/XML on every test and functional syntax on only about a fifth of the in-scope ones |
| Count only the RDF/XML cases | During stage 4 work, 20 Approved cases were found to offer functional syntax only, contrary to the plan's text; they stay in the inventory |
| Hold v0.11.0 until stage 4 passes in full | Acceptance depended on stage 5 features |
| Read the Liebig suite as about 50 file pairs (the plan's estimate) | The manifests define 31 tests; 13 unreferenced files have no expected result and are listed apart |
| Include SPARQL and SWRL tests | Query and rule layers, not DL reasoning |

## Consequences

- The OWL Working Group's test wiki no longer answers; the frozen W3C `all.rdf` is the source.
- Stage results are in [design.md](../../design.md), v0.8 to Stage 4.

## Sources

The plan; CHANGELOG 0.8.0 to 0.11.0; development logs of 2026-12-19 to 2026-12-21. Written after the fact on 2026-12-25.
