---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: GPU question led to profiling; first fix from the profile
---

# Note: Short shared names in the front end, one nominal lookup per concept

Status: implemented

Version: v0.30.0 (6966c5c)

## Problem

In a profile of 14 ORE tasks, string comparison of class and role names (`memcmp`) took up to about 40%, and `Graph.nomOf`, an association-list lookup, 14 to 22% on one DL task.

## Decision

`daliowl` renames the vocabulary to `n0`, `n1`, ... with one shared object per name and prints the original names.
`extensionB` evaluates `nomOf` once per nominal concept, not once per node. Neither needs a new proof (`extensionB_eq` unchanged).

## Alternatives

| Alternative | Why not |
|---|---|
| Integer ids for names throughout, bitsets for candidate sets | planned as "name ids"; a renaming in the front end was the change that left the proofs alone. Ids in the core are not done |
| GPU | the time was in checking small graphs and bookkeeping; [proposed note](../proposed/2026-12-24-gpu-as-untrusted-oracle.md) |

## Consequences

- ore_ont_8744 57 s to 3.3 s, ore_ont_6817 125 s to 29 s, ore_ont_3313 31 s to 12 s. Nearly all of the large gains come from the `nomOf` fix; renaming alone gave only about 5 to 10%.
- String comparison stayed at 25 to 42% on some tasks: pointer equality helps only for equal names, and list membership mostly compares different ones.

## Sources

`docs/2026-12-25-profile-ore.md`, CHANGELOG 0.30.0, commit 6966c5c, agent session logs. Written after the fact on 2026-12-25.
