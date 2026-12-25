# OWL reasoner benchmarks, competitions and evaluation reports (survey, 2026-12-25)

Compiled from the published sources listed below, read for this survey unless marked
**[unverified]** (seen only through an abstract, a search snippet or slides). The purpose is to
know which published numbers Dali Reasoner can be compared with, and under which protocol.
Numbers are the authors' own; none were reproduced here except where stated.

## 1. The ORE competitions (2012 to 2015)

No ORE-style competition took place after 2015; later evaluations reuse the ORE 2015 corpus.

**ORE 2012** (IJCAR 2012, CEUR Vol-858, <https://ceur-ws.org/Vol-858>). Four systems on the
SEALS platform: HermiT, FaCT++, jcel, WSReasoner. No competition report was found
**[results unverified]**.

**ORE 2013** (Gonçalves et al., CEUR Vol-1015, <https://www.ceur-ws.org/Vol-1015/ore2013_report.pdf>).

- Tasks: classification, consistency and satisfiability, each for the DL, EL and RL profiles.
- Corpus: about 200 ontologies per profile, sampled from a pool of 2,499.
- Protocol: 5 min soft and 6 min hard timeout; Xeon 2.33 GHz, 8 GB for the reasoner. Correctness by
  majority vote.
- Classification results:

  | Track | Ontologies | Best |
  |---|---:|---|
  | DL | 204 | HermiT 147 (12.3 s mean) |
  | EL | 200 | ELK 185 (0.9 s mean) |
  | RL | 197 | TReasoner 181 |
  | Live DL | 221 | WSClassifier 153, Konclude 141 |
  | Live EL | 200 | ELK 196 |

**ORE 2014** (Bail et al., CEUR Vol-1207).

- Corpus: a pool of 16,555 ontologies; samples of the smallest-first X: 250 (DL) and 300 (EL)
  for classification.
- Protocol: 3 min (150 s reasoning + 30 s I/O); Xeon 2.33 GHz, 10 GB.
- Medals over all tracks: Konclude 95.5%, ELK 86.4%, MORe 85.7% of expected results.
- Data: dataset <https://zenodo.org/record/10791> (CC0, 1.7 GB), results
  <https://zenodo.org/record/11142>. Per-track counts are in the archive only.

**ORE 2015** (Parsia, Matentzoglu, Gonçalves, Glimm, Steigmiller, J. Automated Reasoning 59(4), 2017,
<https://pmc.ncbi.nlm.nih.gov/articles/PMC6044265/>). 14 reasoners.

- Corpus: 1,920 ontologies, drawn from 21,465 collected (BioPortal, the Oxford library, MOWLCorp
  web crawl), stratified by size from 50 axioms to over 100,000.
- Protocol: live tracks with a 180 s timeout per ontology including parsing; Xeon L5410 2.33 GHz,
  10 GB for the reasoner; a single run. Correctness by majority vote with random tie-breaking,
  which the authors call "clearly unsatisfactory".
- DL classification (306 ontologies; the `pure_dl` track of the corpus):

  | Reasoner | Solved | Timeout | Error | Wrong |
  |---|---:|---:|---:|---:|
  | Konclude | 288 | 7 | 1 | 10 |
  | MORe | 247 | 41 | 2 | 16 |
  | HermiT-OA4 | 237 | 66 | 2 | 1 |
  | HermiT | 236 | 67 | 2 | 1 |
  | TrOWL | 201 | 0 | 35 | 70 |
  | FaCT++ | 200 | 87 | 17 | 2 |
  | Pellet-OA4 | 187 | 105 | 14 | 0 |
  | Racer | 164 | 86 | 2 | 54 |
  | JFact | 128 | 106 | 59 | 13 |
  | Chainsaw | 119 | 171 | 16 | 0 |

- EL classification (298 ontologies):

  | Reasoner | Solved | Timeout | Error | Wrong |
  |---|---:|---:|---:|---:|
  | ELK | 298 | 0 | 0 | 0 |
  | Konclude | 294 | 0 | 0 | 4 |
  | MORe | 294 | 2 | 0 | 2 |
  | ELepHant | 291 | 6 | 0 | 1 |
  | TrOWL | 275 | 0 | 23 | 0 |
  | HermiT | 272 | 26 | 0 | 0 |
  | Pellet-OA4 | 261 | 28 | 9 | 0 |
  | FaCT++ | 244 | 51 | 3 | 0 |
  | Racer | 237 | 38 | 0 | 23 |
  | JFact | 189 | 89 | 2 | 18 |

- Vote ties: 13 in DL classification; five DL classification problems were solved by nobody.
- Corpus: <https://zenodo.org/records/18578>, CC BY-NC-ND 4.0, "intended purely for reasoner
  benchmarking"; each ontology keeps its own license. Dali fetches it with
  `scripts/fetch-ore2015.sh` and never vendors it.

## 2. Evaluations by reasoner developers

| System | Source | Corpus and protocol | Headline |
|---|---|---|---|
| Konclude | Steigmiller, Liebig, Glimm, J. Web Semantics 27–28, 2014 | 6,141 ontologies (datatypes stripped), 5 min, 2× Xeon E5-2440, single thread, OWLlink | timeouts: Konclude 15, HermiT 129, FaCT++ 183, Pellet 355; Konclude and HermiT agreed wherever neither failed |
| ELK | Kazakov, Krötzsch, Simančík, "The Incredible ELK", JAR 53, 2014 | SNOMED CT 2012-01, i7-2630QM, mean of 5 runs | ELK 5.1 s, Snorocket 25.8 s, FaCT++ 425 s, jcel 651 s, HermiT timeout |
| Snorocket 2.0 | Metke-Jimenez, Lawley, ORE 2013 | SNOMED CT in Protégé, i5 3.3 GHz | ELK 9.1 s, Snorocket 26 s, FaCT++ 330 s, HermiT 1,567 s |
| Sequoia (SRIQ) | Bate et al., KR 2016, arXiv 1602.04498 | Oxford repository, 777 ontologies without nominals and datatypes, 5 min | failures: Konclude 8, Sequoia 22, HermiT 42, FaCT++ 132, Pellet 138 |
| Sequoia (SROIQ) | Tena Cucala, Cuenca Grau, Horrocks, DL 2019 | 777 Oxford ontologies, 5 min, 3 runs | Sequoia classified the most (counts in figures only) |
| Whelk (EL+RL) | Balhoff, Mungall, TGDK 2(2):7, 2024 | NCIt and uberon-go-cl-ro, Apple M2 Max | NCIt: ELK 0.4.3 2.4 s, Whelk 24.2 s; uberon: ELK 0.4.3 2.3 s, Whelk 46.8 s |
| PAGOdA | Zhou et al., JAIR 54, 2015 | query answering on LUBM, UOBM, ChEMBL, Reactome, UniProt | **[numbers not read]** |
| RDFox | Motik et al., AAAI 2014 | parallel datalog materialization | up to 13.9× on 16 cores **[abstract only]** |

Konclude's later papers (ISWC 2019, ESWC 2021) are about ABox and parallel reasoning
**[unverified]**. No evaluation paper was found for Openllet, JFact or the HermiT forks; they appear
only as baselines.

## 3. Independent studies

- **Lam, Elvesæter, Martín-Recuerda**, ESWC 2023 DMKG workshop, CEUR Vol-3443:
  - Corpus: all 1,920 ORE 2015 ontologies plus the 20 largest BioPortal ontologies and GALEN.
  - Protocol: 30 min per ontology, 10 iterations, AWS r5.2xlarge.
  - Reasoners: Pellet, FaCT++, JFact, Openllet, HermiT and Konclude.
  - Results: Konclude and HermiT were best, and only Konclude finished every task on GALEN. Correctness was not checked.
- **Gonçalves, Matentzoglu, Parsia, Sattler**, "The Empirical Robustness of Description Logic
  Classification", DL 2013:
  - Corpus: BioPortal 2012 and a web crawl.
  - Protocol: 2 h per ontology.
  - Results: of 288 BioPortal ontologies, all four reasoners classified 234; HermiT failed on 27 and Pellet on 9.
- **OWL2Bench** (Singh, Bhatia, Mutharaju, ISWC 2020; <https://github.com/kracr/owl2bench>,
  Apache-2.0):
  - What it is: UOBM-style TBoxes for the EL, QL, RL and DL profiles, plus generated ABoxes from 50k to 14M axioms.
  - Protocol: 90 min per task.
  - **[result tables unverified]**
- **Scioscia et al.**, J. Web Semantics 2022: an energy-aware benchmarking framework **[not read]**.

## 4. Correctness of mainstream reasoners

- **Lee, Matentzoglu, Parsia, Sattler**, "A Multi-reasoner, Justification-Based Approach to Reasoner
  Correctness", ISWC 2015 (read via companion slides). FaCT++, JFact, HermiT and Pellet were run on 190
  BioPortal ontologies:
  - Class hierarchies disagreed on 9 ontologies.
  - Those 9 held 1,905 entailment disagreements, with 1,622 distinct justifications.
  - The errors involved datatypes and missing asserted axioms.
- **ORE 2015**: counts of wrong answers by vote (see section 1).
- **Verified reasoners**: both report counterexamples for mainstream reasoners, including ontologies that
  HermiT or Openllet call consistent although they are not, and subsumptions that Konclude misses (see section 5).

## 5. Verified, neural and LLM-based reasoners

- **SABRINA** (Lean 4, SROIQ(D) plus DL-safe SWRL; <https://github.com/TheHugoHypothesis/sabrina-reasoner>, MIT):
  - Results reported in its README: 1,854 of the 1,920 ORE 2015 ontologies decided at 60 s with 16 workers, and 350/350 W3C OWL 2 DL tests.
  - Claims: soundness and completeness proved for the inputs it admits; answers are computed by proved code or checked by proved checkers.
  - Not stated: the hardware.
- **Kobayashi-MaRust** (Hoehndorf, arXiv 2612.07506, 2026): Rust with Lean proofs, about 600k lines of Rust and 424k lines of Lean.
  - Corpus: ORE 2015, with 1,708 of the 1,920 ontologies admitted.
  - Protocol: one core, 240 s, 20 GiB per ontology.
  - Results: answers match the reference on 1,653 of the 1,655 ontologies that have one; on the held-out set, KM solves 579 and Konclude 578.
  - Proof coverage: the serial EL loop is verified through Charon/Aeneas; most other theorems are about Lean models of the algorithms; certificate checkers exist but are optional.
- **VEL** (arXiv 2412.08739, 2024): a Coq-verified EL++ reasoner extracted to OCaml. Formalizing it
  found errors in published completeness proofs. **[no evaluation numbers found]**
- **Box2EL** and other embedding methods: predict subsumptions, scored by Hits@k. LLM benchmarks
  (OntoLAMA, OntoURL, DL-Lite studies, LLMs for OWL proofs) probe other tasks. None is sound
  classification, so none is comparable.
- **GPU**: Lazzari, Presutti, Vergari (arXiv 2601.14894, 2026) compile DL ontologies to probabilistic
  circuits on GPU. Soundness and completeness are not stated, and there is no ORE evaluation.
- "OWL Reasoners still useable in 2023" (arXiv 2309.06888) is a software survey without benchmarks.

## 6. What Dali can be compared with fairly

1. **ORE 2015 live classification tracks.** Same public corpus, same samples (306 DL from
   `pure_dl`, 298 EL), and a 180 s timeout including parsing. Two caveats:
   - The hardware dates from 2015. Run HermiT and ELK on the same machine as Dali and report both,
     so that the hardware factor is visible.
   - The reference is a majority vote. Dali's answers carry proofs and checked models, so a
     disagreement can be settled by its certificate.
2. **Full ORE 2015 pool (1,920).** Used by SABRINA (60 s), Kobayashi-MaRust (240 s) and Lam et al.
   (30 min). Their protocols differ from each other, so compare by re-running the baselines
   locally, not by copying their numbers.
3. **ORE 2014** (CC0): usable, but per-track counts have to be taken from the results archive.
4. Only by re-running, or only for order of magnitude:
   - the Oxford repository studies (preprocessed inputs);
   - Konclude 2014;
   - OWL2Bench;
   - SNOMED CT timings (licensed data).
5. Not comparable: embedding and LLM benchmarks.

Corpora and licenses:

| Corpus | License |
|---|---|
| ORE 2014 | CC0 |
| ORE 2015 | CC BY-NC-ND 4.0 |
| BioPortal snapshot 2017 (Zenodo 439510) | CC BY-NC-ND 4.0 |
| OWL2Bench | Apache-2.0 |
| OBO ontologies and OpenGALEN | free, per ontology |
| SNOMED CT | licensed; not redistributable |

Not verified in this survey:
- the OWL2Bench result tables;
- per-reasoner counts in Lee et al. 2015;
- the per-track counts of ORE 2014;
- VEL's numbers;
- Konclude's papers after 2015.
