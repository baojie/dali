# Summary: literature on parallel description logic reasoning, and what Dali could try

## Question and baseline

The reasoner runs on one core. The one parallel experiment (satisfiability tests in batches of 32 on
`Task.spawn`, against v0.39.0, 128 cores) was not kept: faster on 2 of 5 ontologies, at 4 to 12 times
the CPU time ([`../2026-12-25-gpu-literature.md`](../2026-12-25-gpu-literature.md), section 8). What
has been tried elsewhere, and which of it fits Dali? Baseline for the code facts: v0.43.0, Lean 4.36
toolchain sources.

## How to reproduce

Web searches on 2026-12-26 for parallel tableau reasoning, parallel classification, Konclude, ELK,
portfolios and the Lean runtime. The PDFs below were read with `pdftotext`, in the relevant passages
only. ELK and Lean runtime pull requests were seen as search summaries only.

## Results

| Work | What runs in parallel | Reported |
|---|---|---|
| [Quan and Haarslev 2019](https://arxiv.org/pdf/1906.07749) | subsumption tests of a classification; lock-free shared result table, work stealing, HermiT as a black box | machine with four 15-core processors, 1 TB; faster than HermiT mostly below 10,000 concepts |
| [Konclude](https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui.inst.090/Publikationen/2014/StLG14a.pdf) | several levels, from ontologies and queries down to branches of one completion graph | FMA: 79.8, 45.5, 27.1 s with 1, 2, 4 workers. In the same paper ELK on the EL corpus: 706, 637, 591 s |
| [Steigmiller and Glimm 2021](https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui.inst.090/Publikationen/2021/StGl2021-PARQA-TR-ESWC.pdf) | parts of the ABox, each with a partial completion graph, kept compatible by a cache of derivations per individual | scaling depends on the ontology; limited by memory bandwidth and the allocator |
| [Wu and Haarslev 2013](https://ceur-ws.org/Vol-1014/paper_11.pdf) | conjunctive branches inside one test (ALC) | no gain with 2 branches; close to linear with many |
| [ELK](https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui.inst.090/Publikationen/2011/KazKroSim11Concurrent_ISWC.pdf) | EL saturation, one context at a time, lock-free | large gains on large ontologies (summary only); needs saturation, which Dali does not have |

Two facts about Lean that matter:

- `Runtime.markPersistent` exists (`unsafe`, runtime call `lean_runtime_mark_persistent`). Persistent
  objects are not reference counted and are never freed.
- `Task.spawn fn` is defined as `⟨fn ()⟩`, so `(Task.spawn fn).get = fn ()` holds by definition.

## What it shows and does not

Ideas for Dali, in the order to try them. None is measured; the ranking is a judgment.

1. **Mark the knowledge base persistent, then repeat the batch experiment.** This targets one of the
   two recorded causes of failure, atomic reference counts. It can be called in the front end
   (`OwlBench.lean`) without touching a proof. `K.prep`, built inside `classifyCore`, needs the same.
2. **Split the subsumption tests over processes.** Each process computes the rows of some names; every
   row stays certified. No shared memory, but no shared models for pruning either, so more total work.
3. **Race search strategies on hard single tests**, one process per order of disjunctions or search
   variant; the first certified answer wins. Soundness is not affected because the search is untrusted.
   This is an inference of this survey, not a result of the papers above.
4. **A parallel model checker proved equal to the sequential one**, swapped in with `@[csimp]`, with no
   new trust. A check of a small model takes microseconds, so only large ABoxes could gain.
5. **ABox work packages** as in Steigmiller and Glimm. The most work. Dali already dropped a union of
   partial models because checking the union cost too much
   ([`../note/rejected/2026-12-24-runtime-union-of-models.md`](../note/rejected/2026-12-24-runtime-union-of-models.md)).

Not advised now: parallel disjunction branches, which interact with backjumping and conflict learning.

Not shown: how much of the time of the slow ontologies is in subsumption tests, which bounds any gain;
whether marking persistent removes the slowdown; anything from the papers beyond the passages read.

## Next

Done the same day: [`2026-12-26-parallel-sat.md`](2026-12-26-parallel-sat.md). Idea 1 works. The time is
in the satisfiability phase, not the subsumption phase, which lowers the value of idea 2.
