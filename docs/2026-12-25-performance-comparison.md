# Performance against published results: the ORE 2015 classification tracks (2026-12-25)

Latest comparison: [v0.70.0 on the full tracks](#full-rerun-with-v0700-2027-01-02).

Dali v0.35.0 run under the protocol of the ORE 2015 competition, next to HermiT and ELK run on the
same machine and the figures published for the competition. Survey of the benchmarks and sources:
`docs/2026-12-25-benchmark-survey.md`.

## Protocol

| | ORE 2015 (published) | This run |
|---|---|---|
| Corpus | DL classification 306 (`pure_dl`), EL classification 298 | the same files (`scripts/fetch-ore2015.sh`) |
| Time limit | 180 s per ontology, wall time including parsing | the same |
| Memory | 10 GB | 10 GB per process (`MemoryMax`), JVM heap 8 GB |
| Hardware | Xeon L5410 2.33 GHz, one reasoner at a time | AMD Ryzen 9 9955HX3D, 3 ontologies in parallel |
| Correctness | majority vote | same hierarchy as the reference: ELK (EL), HermiT with 600 s (DL) |

`python3 scripts/ore.py reference --track el/classification --reasoner elk --timeout 180` and
`python3 scripts/ore.py run --track pure_dl/classification --reference hermit --timeout 180 --tag=-full`,
with `--jobs 3 --memory 10G --heap 8g`. Results are in `data/ore2015/results/` (not in the repo).

The hardware is newer but the counts are comparable: run here, HermiT solves 272 EL ontologies
(published 272) and 248 DL ontologies in 180 s (published 236), and ELK all 298 (published 298).
So the local machine is worth roughly 12 more DL ontologies for HermiT, and the published tables
can be read directly against Dali's counts.

## Results

Solved: classified within 180 s with the same subsumptions and unsatisfiable classes as the
reference. Dali gave no different answer in either track.

| Track | Dali 0.35 | HermiT (here) | ELK (here) | Published |
|---|---:|---:|---:|---|
| EL (298) | 184 | 272 | 298 | ELK 298, Konclude 294, MORe 294, HermiT 272, Pellet 261, FaCT++ 244 |
| DL (306) | 89 | 248 | | Konclude 288, MORe 247, HermiT 236, FaCT++ 200, Pellet 187, Racer 164, JFact 128, Chainsaw 119 |

Dali's failures: EL 108 timeouts and 6 over 10 GB; DL 210 timeouts, 2 over 10 GB, 5 unsupported
(SWRL rules, rdfs:Literal as a datatype, owl:topDataProperty). Every ontology Dali solved was also
solved by the reference reasoner. The median time of a solved ontology is 1.4 s (EL) and 1.3 s (DL).

By size (logical axioms, from the ORE metadata):

| Axioms | EL: n | Dali | HermiT | ELK | DL: n | Dali | HermiT |
|---|---:|---:|---:|---:|---:|---:|---:|
| up to 1,000 | 90 | 87 | 90 | 90 | 81 | 66 | 80 |
| 1,000–10,000 | 75 | 62 | 74 | 75 | 75 | 12 | 74 |
| 10,000–100,000 | 75 | 35 | 75 | 75 | 75 | 11 | 53 |
| over 100,000 | 58 | 0 | 33 | 58 | 75 | 0 | 41 |

### Rerun with v0.38.0 (2026-12-26)

The same protocol with the v0.38.0 binary (pre-model reuse, nominal edges, assertions checked at their
node): EL 190 (v0.35.0: 184), with 101 timeouts and 7 over 10 GB; DL 97 (89), with 199 timeouts, 5 over
10 GB and 5 unsupported. No different answer, and no ontology solved by v0.35.0 is lost in DL. In EL one is:
ore_ont_13964 took 156 s with v0.35.0 and timed out in this run, but takes 144 s when run alone,
so the loss comes from the load of 3 parallel jobs. In DL, 8 ontologies changed from a timeout to solved
(11016, 12342, 15575, 15682, 5774, 6857, 8019, 8050) and 3 from a timeout to over 10 GB (14776, 15249,
9545). Later versions (v0.41.0 to v0.44.0) were measured only on the ontologies up to 10,000 axioms.

### Rerun with v0.47.0 (2026-12-26)

The same protocol on another machine (AMD EPYC 9355, 32 cores, shared, load 12 to 60), with HermiT run
again on it: Dali EL 207 (72 timeouts, 19 over 10 GB), DL 110 (181 timeouts, 10 over 10 GB, 5
unsupported); HermiT EL 287, DL 257. No different answer, and HermiT solves every ontology Dali solves.
By size, EL Dali / HermiT: 90/90, 68/75, 46/75, 3/47; DL: 72/80, 24/74, 14/58, 0/45. Summary:
[`summary/2026-12-26-ore-full-v047.md`](summary/2026-12-26-ore-full-v047.md).

### Rerun with v0.52.0 (2026-12-27)

The same protocol on the same machine as v0.47.0 (180 s, 10 GB, 4 jobs per track, both tracks at
once): Dali EL 246 (v0.47.0: 207), DL 144 (110), no different answer. By size:

| Axioms | EL: n | v0.47.0 | v0.52.0 | HermiT | DL: n | v0.47.0 | v0.52.0 | HermiT |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| up to 1,000 | 90 | 90 | 90 | 90 | 81 | 72 | 72 | 80 |
| 1,000–10,000 | 75 | 68 | 73 | 75 | 75 | 24 | 42 | 74 |
| 10,000–100,000 | 75 | 46 | 64 | 75 | 75 | 14 | 22 | 58 |
| over 100,000 | 58 | 3 | 19 | 47 | 75 | 0 | 8 | 45 |

The EL gain over 10,000 axioms comes from the saturation model (v0.49.0) and the sparse hierarchy
(v0.50.0); the DL gain from group tests (v0.48.0) and the two merge indexes (v0.51.0, v0.52.0).
Summary: [`summary/2026-12-27-ore-full-v052.md`](summary/2026-12-27-ore-full-v052.md).

### Full rerun with v0.70.0 (2027-01-02)

Dali v0.70.0 solved **298/298 EL** and **194/306 Pure DL** classification tasks.
No checked answer disagreed with the reference. The other rows show published ORE 2015 results.

| Reasoner | EL (298) | Pure DL (306) |
|---|---:|---:|
| **Dali v0.70.0** | **298** | **194** |
| ELK | 298 | — |
| Konclude | 294 | 288 |
| MORe | 294 | 247 |
| HermiT | 272 | 236 |
| FaCT++ | 244 | 200 |
| Pellet | 261 | 187 |

Both runs allowed 180 s per ontology. Dali used 12 GiB and excluded conversion to JSON.
The competition used 10 GB and included parsing. HermiT's separate 287/257 result comes
from the 10 GB run alongside Dali v0.47.0 on December 26, 2026.

The DL column uses the competition list named `pure_dl`. On the separate
315-input DL list, v0.70.0 passed 263. A pass requires a complete match
with ELK or HermiT. Five completions in the union had no usable reference
and were excluded. The competition used majority voting. We ran up to
32 pairs in parallel, one worker per version in succession within each pair.
The [full paired run](summary/2027-01-02-ore-full.md) compares v0.62.0
and v0.70.0 under these same conditions.

## Reading the original results

- Dali is not competitive yet. On DL it is below every reasoner in the published table. On EL it
  would rank after FaCT++. Below 1,000 axioms it is close to the others, except for 15 small DL
  ontologies.
- Size is the main cause. No ontology over 100,000 axioms finishes. Classification does one
  tableau test per candidate subsumption, so many tests per name hurt. Each test also rebuilds the
  views from the whole TBox, and every model is re-checked by the checker. ELK solves these
  ontologies by consequence-based saturation, which Dali does not have (roadmap: EL saturation).
- The pure_dl track is harder than the 165 DL ontologies up to 10,000 axioms in the `dl` track
  used for regression testing, where v0.35.0 classifies 116. Between 1,000 and 10,000 axioms, Dali
  solves 12 of 75 pure_dl ontologies against HermiT's 74. These are the expressive TBoxes the
  roadmap lists as hot spots: nominals, SHOIN(D) and SRIF tests, and blocking with inverses and
  number restrictions (item 1.5).
- What Dali has that the others lack is kept: every answer is a proof or a checked model, and no
  answer differed from the reference. The published table counts wrong answers for most reasoners,
  for example Konclude 10 and MORe 16 in DL.

## Next steps proposed in December 2026

In order of the solved ontologies they are expected to bring, from the size breakdown:
1. EL saturation for the EL fragment of a TBox. It applies to the 58 large EL ontologies, where
   Dali now solves none.
2. Cheaper classification of large TBoxes: fewer tests from told and saturated subsumptions, and
   incremental views.
3. The blocking work of roadmap item 1.5, which affects pure_dl between 1,000 and 100,000 axioms.
