# Summary: DifferentIndividuals as binary digits (v0.41.0)

## Question and baseline

Does the n² reading of DifferentIndividuals make ore_ont_1481 time out, and does an n log n
encoding fix it without changing any answer? Baseline: v0.38.0 (554ccef) with the old readers; ORE
up to 10,000 axioms EL 153, DL 127. Machine: a 32-core, 59 GB workstation with the ORE competition
rerun alongside (3 jobs). Limits: 300 s per ontology, 3 in parallel; 1481 and 2453 alone at 600 s.

## How to reproduce

```
PYTHONPATH=scripts python3 -B -m unittest tests.test_distinct
python3 -B scripts/ore.py run --track el/classification --reference elk --max-axioms 10000 --jobs 3 --tag=-v39
python3 -B scripts/ore.py run --track dl/classification --reference hermit --max-axioms 10000 --jobs 3 --tag=-v39
```

## Results

- ore_ont_1481: 266,085 of 267,925 premises are pairs. Old reader: timeout at 600 s; old reader with
  the pairs removed: 101 s; new reader: 9,140 premises, 139 s, the same hierarchy as ELK, 0 unknown,
  149 of 951 tests answered from the pre-model.
- ore_ont_2453: 3,275 premises instead of 38,475; 24.8 s against 22.6 s, the same hierarchy.
- ORE up to 10,000 axioms with the new readers and the v0.38.0 binary: EL 154 (+1481), DL 127; no
  different answer, no ontology lost.
- Unit tests 72 + 4 new pass. KRSS 5, DIG 45, Liebig 31, WebOnt 182 pass and 0 wrong, modularity 6,
  misc 6, OWL 2 RDF/XML Approved 350/350 and Extracredit 22: as before.

## What they show

The pairs were the cost in 1481: n² negated nominals on every individual. In 2453, after v0.38.0,
they were not; the remaining time there is the search. The measurements are single runs under load.

## Next

- Profile 1481 at 139 s (the pre-model answers only 149 of 951 tests).
- The ORE competition rerun with the current version.
- EL saturation (roadmap).

Note: [`../note/implemented/2026-12-25-different-individuals-as-binary-digits.md`](../note/implemented/2026-12-25-different-individuals-as-binary-digits.md).
