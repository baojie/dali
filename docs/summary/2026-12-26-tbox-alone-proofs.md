# Summary: proofs from the TBox alone, and label sets in the checker (v0.42.0)

## Question and baseline

After v0.41.0, ore_ont_1481 took 139 s and only 149 of its 951 tests were answered from the
pre-model; the other 802 were subsumptions that hold and went to a search from scratch with all
1,063 individuals. Can they be proved without the assertions, and what does the checker cost?
Baseline: v0.41.0 (c612948); ORE up to 10,000 axioms EL 154, DL 127. Machine: a 32-core, 59 GB
workstation with the ORE competition rerun alongside (3 jobs). Limits: 300 s per ontology, 3 in
parallel.

## How to reproduce

```
lake build daliowl dalitest && .lake/build/bin/dalitest
python3 -B scripts/ore.py run --track el/classification --reference elk --max-axioms 10000 --jobs 3 --tag=-v42
python3 -B scripts/ore.py run --track dl/classification --reference hermit --max-axioms 10000 --jobs 3 --tag=-v42
```

The stats line on stderr gives the counts `from the pre-model` and `from the TBox`.

## Results

| Ontology | v0.41.0 | TBox step | plus label sets |
|---|---:|---:|---:|
| ore_ont_1481 | 139 s | 82.9 s | 65.1 s |
| ore_ont_13035 | 159 s | 138 s | 126.6 s |
| ore_ont_2453 | 24.8 s | 17.4 s | 20.0 s |

- 1481 with the TBox step: 802 tests from the TBox, 149 from the pre-model, 0 from scratch.
- Instructions with and without the label sets: 1481 568.6 G to 517.0 G (−9 %), 2453 146.2 G to
  146.9 G (no change). The wall times are single runs under load.
- Profile of 1481 before the label sets: `List.elem` on strings 16–19 %, mostly the checker's atom
  tables; `findAwake` 25 %, `isSatFrom` 21 %, `refine` 10 %, adjacency filters 8 %.
- ORE up to 10,000 axioms with the TBox step: EL 156 (+6566, +8641), DL 128 (+13113), no different
  answer, none lost. On the ontologies both versions classify: EL 1,339 s to 869 s (154
  ontologies), DL 1,955 s to 1,689 s (127).
- With both changes: full build with the kernel proofs, `#print axioms` of `check_sound`,
  `check_eq`, `run_sound`, `unsat_of_gcis`, `indexedCheck_eq_fast` only propext, Classical.choice,
  Quot.sound; random-test counts as before; 76 unit tests pass. The ORE run with both changes was
  still running at release.

## What they show

In classification with nominal TBoxes the ABox is needed for models, not for most proofs: the TBox
alone proved 84 % of the tests of 1481. The checker's cost was list membership, and hash sets help
where labels are long (1481), not where they are short (2453).

## Next

- Check the ORE run with both changes; a patch release if anything differs.
- The rest of 1481 is search from the pre-model (`findAwake`, `isSatFrom`) and adjacency building.
- EL saturation (roadmap).

Note: [`../note/implemented/2026-12-26-tbox-alone-proofs-and-label-sets.md`](../note/implemented/2026-12-26-tbox-alone-proofs-and-label-sets.md).
