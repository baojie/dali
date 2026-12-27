# Summary: choosing optimizations by features of the ontology

## Question and baseline

Can a cheap pass over the knowledge base tell which optimization to use? The test case is the axiom index of
v0.45.0: 19% less time on the 14 profiling tasks, 18% more on one. Workload: all 859 ontologies of the ORE 2015
classification tracks in the sample pool; metric user CPU seconds, outputs compared by checksum, 60 s then
150 s limits, a shared server (load 10 to 38).

## Reproduce

`lake build daliowl`; make the tasks with `scripts/ore.py` logic (one JSON per ontology); print the features
with `DALI_ON=profile-only`; time with and without the index with `DALI_WORK=… scripts/onoff-run.sh index`
(it sets `DALI_OFF=index`); rerun the tasks that hit the limit with a longer one; summarize with
`python3 -B scripts/onoff-analysis.py WORKDIR`.

## Results

- Outputs with and without the index are identical wherever both finish (467 ontologies).
- 208 ontologies take 1 s or more with both: 3992 s with the index, 4635 s without (0.86). EL 0.72; 30,000
  inclusions or more 0.66; fewer than 5,000 inclusions, number restrictions or disjunction: 1.00.
- 5 of the 208 are more than 5% slower with the index, the worst 26% (one run each, under load).
- Always on 3992 s, a rule on the features 3995 s, the best choice per task 3945 s.

## Interpretation

The effect of the index follows the features one expects, but it never costs enough for a switch to pay: a
perfect one is 1.2% better than always on. The slowdown of DL 6817 is not a pattern of the corpus. A switch
is worth trying for an optimization with a high fixed cost or a large possible loss, not for a cheap one.

## Next

- Give `DALI_OFF` a name for pre-model reuse (v0.38.0) and for the grouped tests (v0.48.0) and run the same
  comparison; those are the optimizations that can lose by a large factor.
- The 391 ontologies that do not finish in 150 s are the real target of the speed work; they need a different
  baseline (HermiT on the same server, see the roadmap) before a switch can be judged on them.
- A learned selector only if some optimization shows an uneven effect that rules on the features do not explain.

## Where

Method and tables: [the measurement](../2026-12-27-profile-guided-selection.md); rejected switch:
[the note](../note/rejected/2026-12-27-feature-switch-for-the-index.md); tools: `Dali/Profile.lean`,
`scripts/onoff-run.sh`, `scripts/onoff-analysis.py`.
