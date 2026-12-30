# Hybrid classification for Horn and nearly Horn DL ontologies

Status: implemented

Version: v0.62.0

## Problem

On the DL classification track, proof generation often finished early. On
ore_ont_13444, for example, the EL certificate already indexed 28,119 facts in
under a second. Yet the classifier still timed out in phase 1 testing the
satisfiability of names. Inverse roles kept the TBox out of the model builder.

## Decision

Use the existing positive certificate on the original axioms. For an assertion-free
classification problem outside EL, build a proposed graph from the EL inclusions,
expanding definitions in both directions. Propagate reversed edges so that
inverses can trigger chains. Only a successful check of the whole problem yields
a `CModel`. A checked witness clears a satisfiability test and may refute many
candidate pairs. The implementation uses the actual witnesses as its criterion,
without having to prove that a syntactic reachability analysis is complete.

If an unsupported right side can fire, retry with stronger constraints. For an
upper bound of one on all successors, block sources with multiple targets.
A shared target could make that source satisfiable. Consequently only the
remaining nodes are used, and the entire graph must pass the same checker.
An omitted name remains eligible for independent tests. Group-size probing
and the search rules are unchanged. With `DALI_ON=trace`, rejected graphs
report the first failing concept inclusion or chain found, using interned names.
Other role or graph failures are reported as a group.

## Alternatives

| Alternative | Why it lost |
|---|---|
| Trust the EL projection for negative answers | An omitted axiom can rule out the witness. |
| Interpret inverse roles only in the checker | On 13444 this missed chain conclusions during construction. |
| Block every source of a functional edge | This discarded valid single-target contexts. On 11623 it left 2,123 nodes instead of 3,111. |
| Combine independently built graphs | Shared nominals and cross-component constraints would need care. One checked proposal suffices for the measured gains. |

## Consequences

Projection can fail or leave too many names for the tableau. It does not implement
a complete Horn-SHIQ calculus. See the [experiment](../../summary/2026-12-29-hybrid-horn-classification.md).
The original brief and roster are in commit 93f6b94.

## The ontologies of the count

The DL timeouts of the `pure_dl/classification` track with v0.52.0 at 180 s, as counted by `scripts/ore-horn.py`
(`docs/summary/2026-12-27-horn-count.md`).

All Horn (59):

```
ore_ont_10068 ore_ont_10125 ore_ont_10127 ore_ont_11110 ore_ont_11629 ore_ont_12012
ore_ont_12203 ore_ont_12208 ore_ont_12448 ore_ont_12528 ore_ont_12901 ore_ont_13581
ore_ont_13949 ore_ont_14221 ore_ont_14375 ore_ont_14556 ore_ont_14572 ore_ont_14742
ore_ont_14861 ore_ont_14881 ore_ont_15418 ore_ont_15536 ore_ont_15733 ore_ont_15991
ore_ont_16586 ore_ont_16596 ore_ont_16669 ore_ont_16701 ore_ont_16744 ore_ont_191
ore_ont_2121 ore_ont_2302 ore_ont_2454 ore_ont_2578 ore_ont_2622 ore_ont_318
ore_ont_3274 ore_ont_330 ore_ont_3575 ore_ont_3658 ore_ont_3873 ore_ont_3914
ore_ont_4187 ore_ont_4510 ore_ont_4737 ore_ont_4755 ore_ont_5059 ore_ont_5481
ore_ont_5566 ore_ont_6298 ore_ont_6478 ore_ont_6896 ore_ont_6910 ore_ont_7581
ore_ont_786 ore_ont_8737 ore_ont_8933 ore_ont_9567 ore_ont_9855
```

With 1 to 10 non-Horn inclusions (14):

```
ore_ont_10929 ore_ont_1445 ore_ont_14684 ore_ont_14897 ore_ont_1508 ore_ont_15635
ore_ont_16542 ore_ont_16632 ore_ont_1685 ore_ont_2504 ore_ont_3816 ore_ont_6446
ore_ont_7584 ore_ont_9684
```
