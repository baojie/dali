# Summary: role checks over neighbors, memoized role closures, a value table (v0.47.0)

## Question and baseline

After v0.44.0, ore_ont_960 (a SWEET module, the family behind 17 DL timeouts) still took 6,586 s alone.
Where does the time go once classification tests run, and can it be cut without touching the tests?
Baseline: v0.44.0 (56db9b4); ORE up to 10,000 axioms EL 158, DL 127 (on a loaded 32-core workstation).
The final measurements are on a 128-core, 1 TB server shared with other users, at load 3 to 9, with
v0.44.0 and v0.47.0 run on the same machine. Limits: 300 s per ontology, 3 in parallel.

## How to reproduce

```
python3 -B scripts/ore.py run --track el/classification --reference elk --max-axioms 10000 --jobs 3 --tag=-v47
python3 -B scripts/ore.py run --track dl/classification --reference hermit --max-axioms 10000 --jobs 3 --tag=-v47
python3 -B -c 'import json,pathlib,sys; sys.path.insert(0,"scripts"); import ore; print(json.dumps(ore.task(pathlib.Path(sys.argv[1]))))' \
  data/ore2015/pool_sample/files/ore_ont_960.owl > t960.json
/usr/bin/time -f '%U user' .lake/build/bin/daliowl < t960.json > out.txt
perf record --call-graph fp -p <pid>   # attach after start-up, when only classification tests run
```

## Results

- Profile of ore_ont_960 with v0.44.0 after start-up: `Graph.related` 55 % (35 % in itself), from
  `transStep` (all triples of nodes, about 23 %) and the checker's inverse-role test (all pairs, about
  20 %); building adjacency rows 13 %. After the first two changes: the data-value lookup `valOf` 16 %,
  the role closure in the rows 13 %, `related` 8 %.
- ore_ont_960 alone, on the loaded workstation: v0.44.0 6,586 s; neighbors only 4,816 s; with the
  memoized closures and the value table 3,085 s. On the server: v0.44.0 4,150 s, v0.47.0 1,214 s, byte-equal output. The statistics are the same in
  every run (2,078 sat tests, 907 subsumption tests, 3,072 told, 2,234 from the pre-model, 751 from the
  TBox).
- Instructions on ontologies without these roles: 2453 151.7G to 149.3G, 1481 475.9G to 471.9G, 10908
  3,213.7G to 3,139.6G; outputs identical.
- ORE, v0.44.0 against v0.47.0 on the server: EL 158 and 158; DL 129 and 130 (+16303, 300 s timeout to
  254 s). No different answer. Both classify: EL 738 s to 661 s (158), DL 1,092 s to 1,029 s (129).
- The first version of the change made ore_ont_10742 slower (178 s to 236 s and 229 s in two runs): it
  removed duplicates from a node's row with `eraseDups` at every visit, quadratic in the degree. With the
  lists built once per step, sorted and deduplicated, it takes 151 s alone (v0.44.0 177 s) and 153 s in the
  ORE run, with byte-equal output.
- Full build with the kernel proofs; `#print axioms` of `check_sound`, `run_sound`, `check_eq`,
  `assertsRef_eq_assertsFast`, `adjacency_eq_fast`, `valTable_eq_fast`, `indexedCheck_eq_fast`,
  `split_eq_fast`, `checkIdx_sound`: only propext, Classical.choice, Quot.sound. Random-test counts as
  before; unit tests pass; KRSS 5, DIG 45, Liebig 31, WebOnt 182 with 0 wrong, modularity 6, misc 6,
  OWL 2 RDF/XML Approved 350/350, Extracredit 22.

## What they show

The quadratic loops were in role checks, not in the tableau rules, and restricting them to the
adjacency rows removes them without a new proof obligation beyond "related nodes are in the row". The
SWEET family still needs a large constant per test: 960 is about four times over the limit, and the
number of tests (3,072 told subsumptions, 907 subsumption tests) is now the cost to attack. The
slowdown of 10742 shows that a change found on one profile has to be measured on the whole set: the
targeted ontology alone would not have shown it.

## Next

- Rows are still built several times per check (in `transStep`, the checker, `assertsFast`, `fixDefs`):
  share one table per graph.
- Fewer tests for the SWEET family: roadmap 3.5 item 5 (definition order, no search for ⊥).
- EL saturation on the CPU (`2026-12-26-el-saturation-gpu.md`).

Note: [`../note/implemented/2026-12-26-neighbor-only-role-checks.md`](../note/implemented/2026-12-26-neighbor-only-role-checks.md).
