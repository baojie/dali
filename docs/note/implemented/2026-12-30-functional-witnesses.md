# Shared witnesses for functional roles

Status: implemented

Version: v0.63.0

This is the first model change from the [A7 brief](../proposed/2026-12-30-horn-shiq-saturation.md).
On six Horn inputs the first graph violated global functionality. The
restricted graph passed by dropping sources and left expensive phase 1 tests.

For each surviving source with several targets of a globally functional role,
collect their original filler names. Use a fresh context with these seeds and
redirect the source's demands, including demands on subroles. Keep the
original targets available for other sources. Identical seed sets can reuse
a context. Rebuild the closure because a new conjunction may fire a rule.
A new demand outside the seed set retains its own edge until the next pass.

Six passes bound this attempt. An inverse declaration on a functional role
disables it. A graph violating any original inclusion or role constraint
cannot be used. The restricted proposal and tableau remain the fallback.
The change provides witnesses for satisfiability and non-subsumption.
Positive subsumptions still require the existing certificate or tableau.

See the [measurements](../../summary/2026-12-30-functional-witnesses.md).
