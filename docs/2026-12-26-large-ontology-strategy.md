# Large ontologies: why Dali falls behind HermiT, and what to do (2026-12-26)

## The gap

ORE 2015 classification, full tracks, 180 s and 10 GB per ontology (v0.35.0;
`2026-12-25-performance-comparison.md`). Solved ontologies by size in logical axioms:

| Axioms | EL: n | Dali | HermiT | DL: n | Dali | HermiT |
|---|---:|---:|---:|---:|---:|---:|
| up to 1,000 | 90 | 87 | 90 | 81 | 66 | 80 |
| 1,000–10,000 | 75 | 62 | 74 | 75 | 12 | 74 |
| 10,000–100,000 | 75 | 35 | 75 | 75 | 11 | 53 |
| over 100,000 | 58 | 0 | 33 | 75 | 0 | 41 |

On small ontologies Dali is close; the gap grows with size. The cause is the complexity of the method,
not its constant factors.

## Causes

1. **One model per class.** Classification searches a model for every name and for every candidate
   pair that the models leave open, and the checker verifies each model against the knowledge base.
   The cost is roughly the number of names times the cost of a test, which itself grows with the
   knowledge base. HermiT also tests name by name, but checks nothing and prunes candidates with every
   model it builds.
2. **Quadratic tables.** `Hier.sub` is an `Array (Array Bool)`. Each entry is a pointer-sized slot, so
   20,000 names take 3.2 GB and 100,000 names 80 GB. Above 100,000 axioms this alone rules out an
   answer, and it matches the runs that hit 10 GB.
3. **No saturation for EL.** ELK classifies all 298 EL ontologies. An unverified EL saturation outside
   Dali takes 4.6 s on an ontology with 533,880 names (`summary/2026-12-26-el-saturation-gpu.md`),
   while Dali gives no answer within 300 s on one with 35,033.
4. **Front end, memory, one thread.** Not measured by phase on large inputs yet.

## Measures, by expected gain

1. **EL saturation with certificates** (the 58 + 75 large EL ontologies, and the EL part of DL ones).
   The saturation is one canonical model: one check refutes every non-subsumption, instead of one
   check per name. Each subsumption comes with a derivation that a checker in Lean verifies; the
   soundness of each rule is proved once, and checking is linear in the size of the derivation.
   Soundness stays in the checker.
2. **Hybrid classification** (MORe's idea; DL ontologies of medium and large size). Names whose
   axioms are in the EL fragment are classified by saturation; tableau tests remain only for names
   that reach non-EL axioms, with the subsumptions and models of the saturation as known and
   possible subsumers.
3. **Tests whose cost is local.**
   - Group satisfiability tests: one search and one check for many names. First measurement:
     ore_ont_960 from 1,214 s to 181 s, ore_ont_10742 from 151 s to 20 s, with the same output.
   - Locality modules per test, so a test carries only the axioms it can reach.
   - Incremental checking: the pre-model is checked once, later models only where they differ. This
     needs a locality lemma for `Graph.check`.
4. **Engineering for size.**
   - A sparse or bit-set hierarchy instead of the n² arrays.
   - Measure the front end (Python reader, JSON) on large inputs.
   - The parallel window of tests (1.6 times on a whole run, `summary/2026-12-26-parallel-scaling.md`).
5. **Measure before building.** Twenty failing ontologies above 10,000 axioms, timed by phase
   (reading, preparation, consistency, satisfiability tests, subsumption tests, checking), to order
   items 1 to 4. At the end, the full tracks under the ORE 2015 protocol (180 s) against HermiT.

## Order

1. Finish and release the group satisfiability tests.
2. The measurement by phase (item 5), together with the sparse hierarchy (item 4), which is the
   hard limit above 100,000 axioms.
3. EL saturation with certificates (item 1), then hybrid classification (item 2).
4. Locality modules and incremental checking (item 3), as the measurement of step 2 decides.
