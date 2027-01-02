---
created: 2027-01-02 03:35 -0800
issue: 2569
context: ORE 9054
---

# Discharge data inclusions into the universal relation

Status: implemented

Version: v0.74.0 (1c61845)

## Problem

[OWL 2 DL §11.2](https://www.w3.org/TR/owl2-syntax/#The_Restrictions_on_the_Axiom_Closure)
restricts this property to the superproperty of a data inclusion. The
product contains every data relation.

## Decision

Remove such premises and goals
before generating typing axioms. Preserve an empty list of goals for an
entailed query. Reject other logical uses. Materializing finitely many
edges would fail to represent the universal relation.

Both readers use the same reduction. The Lean checker is unchanged.

## Alternatives

| Alternative | Why not |
|---|---|
| Enumerate all data values | A finite model cannot enumerate the entire data domain. |
| Ignore arbitrary uses | A range constraint on the full relation need not hold. |

## Consequences and sources

See the [tests](../../summary/2027-01-02-top-data-property.md).
