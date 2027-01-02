---
created: 2027-01-02 03:38 -0800
issue: 2569
context: ORE 9600 and OWL 2 numeric facets
---

# Partition irrational witnesses at rational endpoints

Status: implemented

Version: v0.75.0 (971fd90)

## Problem

A single unordered sort loses interval membership.

## Decision

Collect all rational
facet endpoints across the task before lowering the ranges. Rational
witnesses still use exact comparisons. For irrational witnesses the
strict and inclusive comparisons agree at each rational cut. Between
consecutive cuts and in both tails there are infinitely many choices.
Map any finite set of required distinct witnesses injectively into the
corresponding interval and conversely. The checker already understands
disjoint infinite sorts. See [OWL 2 §4.1](https://www.w3.org/TR/owl2-syntax/#Real_Numbers.2C_Decimal_Numbers.2C_and_Integers).

The string pattern in 9600 quotes a tilde. Accept that spelling as a
compatibility extension. Reject other unknown escapes to avoid silently
changing a pattern. No Lean checker change.

## Alternatives

| Alternative | Why not |
|---|---|
| Use rational values alone | The difference between real and rational types would be empty. |
| Use separate cuts for each document | A premise and a goal could disagree on the interval containing the same witness. |

## Consequences and sources

See the [tests](../../summary/2027-01-02-real-facets.md).
