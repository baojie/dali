---
created: 2027-01-01 22:50 -0800
issue: 2569
context: ORE 4572, functional data properties
---

# Preserve subjects and index literal values

Status: implemented

Version: v0.69.0

## Problem

Different values of a functional data property prevent sharing the
subject. Checking a graph with many distinct values can in turn spend
quadratic time comparing values or looking them up in a list.

## Decision

For a large ABox with data, no definitions and the supported simple
TBox shapes, project object assertions into EL. Add atomic domains
and ranges, saturate and attach the actual data edges. Each distinct
literal needs only one node. The original assertions, all role axioms
and the whole TBox must pass Graph.checkLocal. Keep the old fallback.
Skip validation of a TBox seed that would be discarded for containing
values. The full consistency check still runs.

Graph.checkVals_fast proves the compiled hash-set test equivalent to
Nodup on the list of values. The set compares actual values even if
hashes collide. Graph.atValue_eq and the local and assertion row
proofs justify table lookup. The existing Graph.checkLocal_sound and
Graph.check_sound still establish the result. The internal row helpers
gciAtRow and holdsRowB now take a value table.

## Alternatives

| Alternative | Why not |
|---|---|
| Keep a single subject | Functional data properties can force distinct subjects. |
| Trust the data edge builder | A key collision or a missed range would escape validation. |
| Build the value table per inclusion | Repeats work proportional to graph size even for unrelated axioms. |
| Check every proposed seed | With the data split, only a valueless seed can be used. |

## Consequences

The proposal adds memory for indexes and might fail for constraints
omitted during saturation. A rejection proves nothing.

## Sources

[Measurements](../../summary/2027-01-01-indexed-literals.md)
