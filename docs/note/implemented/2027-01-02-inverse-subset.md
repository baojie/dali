---
created: 2027-01-02 03:28 -0800
issue: 2569
context: ORE 13581
---

# Try subset blocking with inverse roles during classification

Status: implemented

Version: v0.72.0 (9f760ba)

## Problem

The first expensive query builds thousands of nodes without making a
choice.

## Decision

Reuse an earlier live node whose label contains the new label,
including across sibling subtrees. Apply the same policy when extracting
a graph. Limit this experiment to inverse roles without chains or
pre-model reuse. Other searches keep their previous blocking policy.

An inverse universal at the reused node can impose a new requirement on
a predecessor. Thus this is only a proposal. The existing model checks
must still succeed, and a refutation still needs the existing proof.
Retry unresolved individual queries with ancestor blocking, including
when the first search runs out of fuel. Unsuccessful groups can split
as before. The extra attempt can cost a second fuel budget.

## Alternatives

| Alternative | Why not |
|---|---|
| Change branching order | The slow search on 13581 had no branches. |
| Fold without retry | The first trial left 20 unresolved on 6298. |

## Consequences and sources

See the [measurements](../../summary/2027-01-02-inverse-subset.md).
