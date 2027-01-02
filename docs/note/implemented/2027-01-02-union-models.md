---
created: 2027-01-02 02:38 -0800
issue: 2569
context: ORE 1508 and the nearly Horn roster
---

# Two models for unions

Status: implemented

Version: v0.71.0

An EL projection can lose both directions of a union definition.
For A ≡ B ⊔ (C ⊔ D), the projection that drops the definition need
not be a model. Excluding A can fail the reverse inclusion too.

Read definitions in both directions and flatten outer unions recursively.
Split a left union into one inclusion per alternative. Try two runs of
saturation, choosing the first alternative of every right union in one
run and the last in the other. Retain all requested names by adding
reflexive inclusions. A choice strengthens the requirements, so no
positive answer follows from this saturation. Submit each graph to
the existing whole-KB checker. A node in A outside B refutes A ⊑ B
even if some other checked model puts every A in B.

Try this only without a seed or an earlier classification model, with
no inverse roles or assertions, at least one right union and all arms
in the positive EL syntax. These restrictions bound the scope of the
heuristic. They have no bearing on checker soundness. Two runs do not
enumerate every combination. See the [experiment](../../summary/2027-01-02-union-models.md).
