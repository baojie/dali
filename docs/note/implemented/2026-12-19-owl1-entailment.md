---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: stage 3: OWL 1 manifest suites
---

# Note: Python front end for RDF/XML, entailment checked in Lean by violation concepts

Status: implemented

Version: v0.10.0 (71d2868)

## Problem

The Liebig and WebOnt suites are RDF/XML and ask entailments, including role axioms, which the KB could not query.

## Decision

Unverified Python readers (standard library) produce the KB and goals. `Dali/Entail.lean` turns each
goal into satisfiability of a violation concept with a fresh nominal; a positive answer is a proof,
a negative one a checked model with a witness node. See [design.md](../../design.md), v0.10.

## Alternatives

| Alternative | Why not |
|---|---|
| Write the RDF/XML reader in Lean | Reason for Python not recorded; readers are outside the proofs either way |
| Ignore ontology headers in conclusions | An early run accepted Ontology/003 wrongly; such goals are now unsupported |
| Expand any cardinality | A test asking for 60,000 successors hit the 12 GiB cap; above 255 the answer is "unknown", never a truncated bound |
| Treat datatype properties as object properties | It would change the reasoning task |

## Consequences

- Imports are resolved only from local files, never fetched.
- The 255 budget was later revisited (see the [roadmap](../../2026-12-24-roadmap.md), item 1).

## Sources

[design.md](../../design.md) v0.10; CHANGELOG 0.10.0; development logs of 2026-12-20. Written after the fact on 2026-12-25.
