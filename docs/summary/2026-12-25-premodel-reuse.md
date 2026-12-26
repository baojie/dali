# Summary: pre-model reuse and nominal assertions (v0.38.0)

## Question and baseline

Why do small ORE EL ontologies time out, and does reusing the model of the ABox fix it (roadmap
1.5, item 2b)? Baseline: v0.35.0 results on ORE 2015 up to 10,000 axioms (EL 150, DL 116 of 165),
and v0.37.0 for the attribution below. Machine: a 32-core, 59 GB workstation, other runs alongside.
Limits: 300 s per ontology, 4 in parallel, 12 GB each (ORE runs); 300 s, 3 in parallel, 10 GB
(attribution).

## How to reproduce

```
lake build daliowl dalitest && .lake/build/bin/dalitest
python3 -B scripts/ore.py run --track el/classification --reference elk --max-axioms 10000 --tag=-v38
python3 -B scripts/ore.py run --track dl/classification --reference hermit --max-axioms 10000 --tag=-v38
```

## Results

- ore_ont_2453 (801 axioms in the metadata, 38,475 premises, 415 individuals, 17 hasValue
  axioms in the TBox): 180 s timeout; `nomLink` plus pre-model reuse still a timeout; each
  assertion checked at its node 175 s; ∃r.{b} as one edge test 33 s; hash map for the node of a
  nominal 21 s (22.6 s on the release tree). 108 of 143 tests were answered from the pre-model.
- ORE up to 10,000 axioms, against v0.35.0: EL 153 (+3: 6226, 2453, 13035), DL 127 (+11: 8006,
  9096, 8941, 1340, 13383, 3640, 10702, 3905, 11016, 5564, 14450). No different answer, no ontology
  lost. On the ontologies both classify: EL 1,206 s to 831 s, DL 2,577 s to 1,245 s (summed).
- Attribution (v0.37.0, which has the v0.36.0 checker change, against v0.38.0 on the 14 gained
  ontologies, one run each): all 14 time out at 300 s with v0.37.0, so the gain is from this round.
  With v0.38.0 they take 16 s to 204 s. Nine answer most tests from the pre-model (EL 6226, 2453,
  13035; DL 8006, 9096, 13383, 10702, 11016, 5564). Five use no pre-model (DL 8941, 1340, 3640, 3905,
  14450: the path was not taken; why was not checked), so their gain is from `nomLink` and the
  assertion check.
- ore_ont_1481 (1,063 individuals, 267,925 premises): still a timeout at 600 s.
- Random tests: the same counts. DL'98 exact 29, erratum 2; DIG 45 pass; Liebig 31; WebOnt 182
  pass, 0 wrong; OWL 2 RDF/XML Approved 350/350, Extracredit 22. Axioms of `check_sound`,
  `check_eq`, `exec_sound`, `run_sound`: `propext`, `Classical.choice`, `Quot.sound`.

## What they show

For TBoxes with nominals, the cost was the ABox expanded again in each test and a checker that
evaluated every assertion everywhere; both are now local. The summed times mix two changes
(v0.36.0 and this round) and were measured under different load, so they bound the gain only
loosely. Ontologies like 1481 need a cheaper reading of `DifferentIndividuals` (n² axioms) and a
cheaper search, not the checker.

## Next

- A native reading of `DifferentIndividuals` instead of n² pairs.
- The full ORE competition rerun (180 s, all ontologies) with v0.38.0, still running; results go
  to `docs/2026-12-25-performance-comparison.md`.
- EL saturation (roadmap).

Note: [`../note/implemented/2026-12-25-premodel-reuse-and-nominal-assertions.md`](../note/implemented/2026-12-25-premodel-reuse-and-nominal-assertions.md).
