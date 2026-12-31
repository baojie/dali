# Where ten Horn classifications stalled before phase 1

## Sampling v0.64.0 (39aae8c)

Use the JSON tasks from the [A6 experiment](2026-12-29-hybrid-horn-classification.md).
Build `daliowl` with Lean 4.36.0. Run under GDB with `DALI_ON=trace`,
one 16 GiB scope per process without swap. Stop the inferior every four
seconds, record the last trace marker, collect `thread apply all bt 32`
and continue. Inspect the worker because the main thread waits in a join.
Take six samples after the marker, with a limit of 65 stops per input.
Counts include callers and callees and are not independent time estimates.

| ORE input | Interval | Observed stacks |
|---|---|---|
| 14572 | prepared | EL.saturate 6/6, including onEdge and State.edge |
| 9724 | prepared | EL.saturate and onEdge 6/6 |
| 14742 | prepared after abstraction | EL.saturate 6/6, onEdge 5/6 |
| 8737 | prepared | EL.saturate 6/6, onEdge 5/6 |
| 16744 | prepared | EL.saturate and onEdge 6/6 |
| 11207 | abstraction | searchLearn 65/65, findAwake 56/65 |
| 14556 | EL model false | premodel search, findAwake 6/6 including range and filter |
| 3658 | EL model false | findAwake and FState.refresh 6/6 |
| 4572 | EL model false | findAwake 6/6, FState.refresh 5/6 |
| 15615 | EL model true | FState.refresh 6/6, copying the status prefix in 3/6 |

In the earlier 11207 trace, abstraction started at 0.275 s and returned
at 197.591 s. Preparation was reported at 197.672 s. Under the debugger
the run never left abstraction in the sampling window. Profiling the
small interval after preparation alone would miss almost all its cost.

14572 and 9724 have 58 transitive roles. On 14742 the two transitive
roles are inverses. On 8737 and 16744 the relation RO_0002158 is both
symmetric and transitive. Those two inputs have 2,544,786 and 3,137,899
existential inclusions. The five EL samples point to constructing
closure edges before any local model check. Investigate a smaller
checked model separately from the blocking change.

## Isolating the update

At index j the old code appended to a shared array of size j, read the
new value, then appended it to the original prefix. Recomputing every
status this way copies a quadratic number of entries. The replacement
returns one status. Five of six follow-up samples on 15615 then showed
list membership in that calculation. For full passes, materialize sets
of dead nodes and roots before the fold. A first attempt returning a
predicate moved construction under its node argument in generated C.
The final C builds the two sets in FState.refresh outside the node loop.

On one shared 32-thread workstation, using a 200 s cutoff and 16 GiB
per worker, 15615 timed out before the change. It took 160.31 s with
only the single-entry change and 80.33 s with both changes. Load varied
and these are individual observations. For each completion we discarded
blank lines, sorted with `LC_ALL=C sort -u` and compared with the HermiT
TSV using `comm -23` and `comm -13`. Both differences were empty for
all 26,625 lines. See the [implementation note](../note/implemented/2026-12-31-blocking-refresh.md).

## Paired validation

On a shared 64-core CPU server, alternate the order by input and run
one binary at a time per pair with the same JSON, one Lean thread,
12 GiB per scope and no swap. The three target pairs ran alongside
six regression pairs. Worker elapsed time includes TSV output and
excludes input conversion and reference comparison. At 200 s, 15615
passed in 198.191 s before and 51.185 s after. Both versions timed
out on 3658 and 4572. Those two need more than this fix.

At 180 s on the classification lists up to 10,000 logical axioms,
EL passed 165 in both versions and DL went from 147 to 148 of 165.
The only change was 15615, from timeout to 49.482 s. No losses or
disagreements. Use ELK for EL and HermiT for DL, checking shared
inputs once with ELK. These timings vary across machines and runs.

The four random baselines were 2691/309/0, 2698/302/0, 2793/200/7
and 2518/464/18. SHOQ gave 2610/390 with zero disagreements.
KRSS passed five, DIG gave 45/0/3/1, and all 76 Python tests passed.
The 16 theorem audits used only propext, Classical.choice and Quot.sound.
Both editions of the notes and lecture 5 slides built.
