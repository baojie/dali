---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Request to read every OWL 2 syntax
---

# Note: Turtle, N-Triples, OWL/XML and Manchester readers in Python, feeding the existing translations

Status: implemented

Version: 0.25.0, cb7903d

## Problem

Only RDF/XML and functional syntax could be read; OWL 2 defines five.

## Decision

Each new reader produces the input of an existing translation (triples, or the functional parse
tree), so there is no new trusted code and no Lean change. Printers allow round trips; the OWL API
(through ROBOT's jar, not vendored) renders the test documents for comparison. See
[design.md](../../design.md), "All OWL 2 syntaxes".

An error found: ontology headers were first dropped from all conclusions, and an OWL 1 test then
answered wrong. In OWL 1 a header in a conclusion claims that the premises have one
(`Ontology/Manifest003`), in OWL 2 it claims nothing.

## Alternatives

| Alternative | Why not |
|---|---|
| A separate translation per syntax | Reusing the two translations keeps one place for the meaning of each construct. |
| Convert with the OWL API at run time | No discussion is recorded; the API serves only as a test renderer. |

## Consequences

All W3C RDF 1.1 Turtle and N-Triples tests pass. Approved 350 from every syntax, no wrong answer;
WebOnt 175 (from 162), partly because tests with datatypes in their manifest are no longer skipped.
When all syntaxes run in parallel the two wine checks can exceed 15 s.

## Sources

Commit cb7903d, CHANGELOG 0.25.0, design.md, and the agent session record. Written after the fact on 2026-12-25.
