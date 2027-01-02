---
created: 2027-01-02 03:38 -0800
issue: 2569
context: ORE 1270 and cross-document entailment
---

# Resolve datatype definitions in their source document

Status: implemented

Version: v0.76.0

## Problem

A query can use a defined datatype without sharing the prefix bindings
or local RDF nodes of the premises. In functional syntax the recursion
path also disappeared under Boolean range constructors. ORE 1270 has a
different problem. It declares custom datatypes without defining them.

## Decision

Expand prefixed names in the defining document and resolve RDF ranges
in the premise graph. Carry the recursion path through complements,
intersections and unions. Check definitions even if no axiom uses them.

In the functional reader's named-class classification path, defer named
data property ranges until all uses of their properties are known.
Preserve the ranges if the property has another logical use, including
in a key or inclusion. For an isolated property, every model of the
remaining axioms extends to a model of these ranges by interpreting
the property as empty. This preserves all named classes and any individual
with the same IRI. Conversely, forgetting the ranges preserves a model.
Never apply this reduction to arbitrary entailment queries.

## Alternatives

| Alternative | Why not |
|---|---|
| Read an undefined type as every value | This could accept an invalid witness for an active property. |
| Drop all range axioms | An asserted string can contradict an integer range. |
| Substitute raw syntax from the premises | A different prefix binding or graph could change its meaning. |

## Consequences and sources

The readers remain outside the Lean proof boundary. Active custom ranges
still require definitions. See [OWL 2 §9.4](https://www.w3.org/TR/owl2-syntax/#Datatype_Definitions)
and the [measurements](../../summary/2027-01-02-datatype-scope.md).
