# Summary: assertions through the adjacency rows, and what range absorption could give (v0.44.0)

## Question and baseline

Roadmap 3.5 lists range absorption second. Do ranges matter in the remaining timeouts, and what does
the profile of such an ontology show? Baseline: v0.42.0 (27d8035) and v0.43.0 (688c01d); ORE up to
10,000 axioms EL 156, DL 128. Machine: a 32-core, 59 GB workstation shared with other jobs (load
average 44 to 50 during the ORE run). Limits: 300 s per ontology, 3 in parallel.

## How to reproduce

```
python3 -B scripts/ore.py run --track el/classification --reference elk --max-axioms 10000 --jobs 3 --tag=-v44
python3 -B scripts/ore.py run --track dl/classification --reference hermit --max-axioms 10000 --jobs 3 --tag=-v44
perf record --call-graph fp .lake/build/bin/daliowl < task.json   # build with -fno-omit-frame-pointer
```

## Results

- Range axioms (⊤ ⊑ ∀r.C) in the ontologies up to 10,000 axioms: the 9 EL timeouts have none. 24 of the
  32 DL timeouts have some; 17 of them are variants of one family (SWEET) with 500 to 700 ranges and
  about 12,000 premises.
- Profile of ore_ont_960 (v0.42.0): `roleB` 21 %, called from the checker's test of assertions.
  After the change `roleB` is gone from the profile; `related` is 13 %, of which the inverse-role check
  of the indexed check about 4 % and `transStep` in the search about 4 %.
- ore_ont_960 alone with v0.44.0: 6,586 s, 2,985 tests (2,234 from the pre-model, 751 from the TBox),
  845 MB. Both v0.42.0 and v0.44.0 time out at 1,200 s.
- ore_ont_1481 65.1 s to 58.7 s alone; ore_ont_2453 20.0 s to 16.8 s.
- ORE: EL 158 (+10742, +3349), DL 127. ore_ont_10908 went from 258 s to a timeout in the run; run alone
  at the same time, it takes 277.6 s with v0.44.0 and 285.8 s with v0.42.0, with the same statistics, so
  the loss is load. No different answer. Both versions classify: EL 1,139 s to 755 s (156), DL 1,337 s to
  1,410 s (127).
- Full build with the kernel proofs; `#print axioms` of `check_sound`, `check_eq`, `run_sound`,
  `assertsRef_eq_assertsFast`, `indexedCheck_eq_fast`: only propext, Classical.choice, Quot.sound.
  Random-test counts as before; unit tests pass; KRSS 5, DIG 45, Liebig 31, WebOnt 182 with 0 wrong,
  modularity 6, misc 6, OWL 2 RDF/XML Approved 350/350.

## What they show

The SWEET family needs about 2.2 s per test and three thousand tests; a 22-fold gain would be needed
for 300 s. Range absorption saves one ∀ label and one rule step per edge, since ranges are already
absorbed as domain items, so it cannot close that gap alone. It stays on the list, measured against a
smaller cost. The checker change helps where graphs are large (pre-models), not in DL TBoxes with
small models, and the DL timing difference is within the load noise.

## Next

- Range absorption: measure the label and rule counts it would save in 960 before implementing.
- The inverse-role check over all node pairs (about 4 % in 960) can use the rows as `checkIncl` does.
- For the SWEET family the number of tests matters: 3,072 told subsumptions and 907 subsumption tests.

Note: [`../note/implemented/2026-12-26-assertions-through-adjacency-rows.md`](../note/implemented/2026-12-26-assertions-through-adjacency-rows.md).
