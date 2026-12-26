---
created: 2026-12-26 05:17 -0800
author: baojie
issue: -
context: profile of ORE 2015 classification; refine was 16 to 19 percent of EL 9612 and EL 15793
---

# Note: candidate superclass rows that visit only the remaining entries

Status: implemented

Version: v0.43.0 (688c01d)

## Problem

`refine` in `Dali/Classify.lean` narrows the candidate superclasses of a name with every checked model: for
each node and each name true there, it cleared the entries of a row of `n` names that are false at that node.
That is `n` steps per hot name and node, although after the first model a row keeps few entries.

## Decision

The rows of `cand` are `CRow`: `untested`, `full` (all names, no storage, not yet refined) or
`part bits lst` (the names still possible, as a list to iterate and a byte table for membership).
`CRow.meet` of a `full` row is one pass over `n`; of a `part` row it visits only `lst`. The entries cleared are
the same as before, so candidates, test order and answers do not change. Nothing in the checker changed; the
models are still checked by `Graph.check`. No proof was added or needed: this is search bookkeeping.

## Alternatives

| Alternative | Why not |
|---|---|
| Rows as `ByteArray` with the same loop | No gain: the cost is the iteration count, not the width of the entries. See [the rejected note](../rejected/2026-12-26-byte-rows-for-refine.md) |
| Bit rows (64 entries per word) | `ByteArray` has no 64-bit access in Lean 4.37 and `Array UInt64` is boxed; not tried beyond that reasoning |
| `refine` once per distinct set of true names | Measured, no gain: nodes of a model rarely share their set of names (EL 9612 7.67 s against 7.76 s) |

## Consequences

User CPU over the 14 profiling tasks, against a binary built from the parent source, outputs identical, `dalitest`
printing the same counts: 90.5 s to 82.8 s. EL 1493 5.37 s to 3.41 s, DL 15944 4.47 s to 3.45 s, EL 9612
7.48 s to 6.21 s, DL 13762 unchanged. The baseline did not include v0.42; after the merge the build was
checked, the 14 tasks were not rerun against v0.42 alone (the version series, which does, has 0.43 at 85.5 s
against 93.4 s for 0.42).

## Sources

`docs/2026-12-25-profile-ore.md` step 12; `docs/2026-12-26-version-speedup.md`. Written after the fact, the
same day.
