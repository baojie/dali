# Universal restrictions in certificates and witness construction

Status: implemented

Version: v0.64.0

On 12012 the v0.63.0 restricted proposal dropped sources that needed a
universal restriction. The surviving graph left phase 1 tests unresolved.
Adding a name to a shared filler everywhere could affect unrelated sources.
Instead, index the destination by source, role and original filler.
Use canonical sorted seed lists to share equal obligations. Recompute
the closure to account for labels derived from newly combined fillers.
The attempt allows six passes and at most three times the original
number of normalized contexts. Failure leaves the restricted attempt
and tableau available. Only a whole-KB check can validate a graph.

The independent positive rule combines two facts with matching source
and role. Limit the writer to conjunctions requested inside existentials
on left sides. This trades completeness for a finite set of goals.
The checker uses two array lookups per step and validates both equalities.
The proof of `ELCert.check_sound` covers the new case via `concl_sound`.
See [results](../../summary/2026-12-30-universal-witnesses.md) and the
[open A7 brief](../proposed/2026-12-30-horn-shiq-saturation.md).
