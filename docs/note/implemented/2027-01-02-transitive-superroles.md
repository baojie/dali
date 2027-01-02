---
created: 2027-01-02 01:29 -0800
issue: 2569
context: ORE 14572 and 9724
---

# Index transitive superroles in both directions

Status: implemented

Version: v0.70.0

For every neighbor restriction ∀s.C, the finder used to traverse all
transitive roles t, testing r ⊑ t again on the same edge. The backward
case instead tests the inverse of r against t. Both tests depend only
on the direction and role of the edge.

Filter the transitive list against each side of the cached role closure
when building the fast search context. Preserve list order, including
inverses. Look up the list once per live edge with restrictions, using
the same filter on a cache miss or in kernel mode. Try direct propagation
before transitive propagation as before. The test t ⊑ s stays inside
the restriction loop. The checker still derives the premises from the
role axioms. See the [measurements](../../summary/2027-01-02-transitive-superroles.md).
