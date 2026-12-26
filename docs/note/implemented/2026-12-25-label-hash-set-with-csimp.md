---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: profile-driven optimization of the model check
---

# Note: Label hash set in compiled code, plain scan in the kernel

Status: implemented

Version: v0.32.0 (4787419), corrected in v0.32.1 (72345a6)

## Problem

`Graph.relevant` scanned every node's labels for every inclusion and definition at each check (about half the run on ORE classification tasks).

## Decision

Collect the labels once in a hash set (`labelSet`, `mayHoldS`, `mayHoldS_eq`). `relevantRef` keeps the plain definition and `@[csimp] relevantRef_eq_relevantSet` makes compiled code use `relevantSet` at every graph size.
The same three axioms as before.

## Alternatives

| Alternative | Why not |
|---|---|
| Hash set everywhere in `relevant` | the `decide` proofs (`Ancestry.lean` and others) run the reasoner in the kernel, which cannot reduce hash sets; the build failed |
| Hash set only for graphs of 8 or more nodes (v0.32.0) | kept the kernel proofs, but most classification checks are on small models, so most of the gain was lost |

## Consequences

- ore_ont_1493: 13.2 s (v0.32.0) to 7.1 s (v0.32.1).
- A change to the checker path needs the full `lake build`: building only `daliowl` does not run the kernel proofs, and a test run after a failed build used an old binary.

## Sources

`docs/2026-12-25-profile-ore.md` steps 3 and 3b, commits 4787419, 72345a6, agent session logs. Written after the fact on 2026-12-25.
