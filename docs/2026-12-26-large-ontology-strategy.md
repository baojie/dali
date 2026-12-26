# Large ontologies: why Dali falls behind HermiT, and what to do (2026-12-26)

## The gap

ORE 2015 classification, full tracks, 180 s and 10 GB per ontology (v0.35.0;
`2026-12-25-performance-comparison.md`). Solved ontologies by size in logical axioms:

| Axioms | EL: n | Dali 0.35 | Dali 0.47 | HermiT | DL: n | Dali 0.35 | Dali 0.47 | HermiT |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| up to 1,000 | 90 | 87 | 90 | 90 | 81 | 66 | 72 | 80 |
| 1,000–10,000 | 75 | 62 | 68 | 74 | 75 | 12 | 24 | 74 |
| 10,000–100,000 | 75 | 35 | 46 | 75 | 75 | 11 | 14 | 53 |
| over 100,000 | 58 | 0 | 3 | 33 | 75 | 0 | 0 | 41 |
| all | 298 | 184 | 207 | 272 | 306 | 89 | 110 | 248 |

On small ontologies Dali is close; the gap grows with size. The cause is the complexity of the method,
not its constant factors.

Update with v0.47.0 (same protocol, run on a 128-core server shared with other jobs; the HermiT column
is the earlier run on another machine): EL 207 of 298, DL 110 of 306, no answer different from the
reference. Of the 196 DL ontologies Dali does not solve, HermiT fails on 44 as well (33 timeouts, 11
errors), all above 10,000 axioms. Most of the rest are SHOIN(D) (38 of the timeouts), ALEHIF+(D), SHI,
SROIF and SRIQ. The EL failures are mostly ALE and ALER (inexpressive, large): 88 of them, 81 above 10,000
axioms, all solved by ELK. The 1,000–10,000 DL band (24 against 74) is the one where size does not
explain the gap: it holds the SWEET modules that v0.48.0 classifies in 190 to 275 s, still over 180 s.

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
   - Group satisfiability tests: one search and one check for many names. Released in v0.48.0, used
     when timing shows they pay: ore_ont_960 1,229 s to 187 s, ORE up to 10,000 axioms DL 130 to 138.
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

1. Done: group satisfiability tests (v0.48.0).
2. The measurement by phase (item 5), first on the DL ontologies up to 10,000 axioms that HermiT
   has a reference for and Dali times out on (56 at v0.47.0; rerun with v0.48.0 under 180 s first), then on twenty above
   10,000 axioms; together with the sparse hierarchy (item 4), which is the hard limit above 100,000 axioms.
3. EL saturation with certificates (item 1), then hybrid classification (item 2).
   First step done (v0.49.0): a saturation model, checked by the model checker, refutes the
   non-subsumptions of EL knowledge bases. Certificates for the subsumptions are still to do.
4. Locality modules and incremental checking (item 3), as the measurement of step 2 decides.
