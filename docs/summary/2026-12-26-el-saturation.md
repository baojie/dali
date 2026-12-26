# EL saturation model in classification (v0.49.0)

Note: `../note/implemented/2026-12-26-el-saturation-model.md`.

## Question and baseline

Does one saturation model, checked by the existing checker, speed up classification without changing
any answer? Baseline: v0.48.0 (`6ecf47a`), and for the first measurements v0.47.0 (`8b877d7`).

## How to reproduce

Build `daliowl` at both commits. On the same machine, classify each ORE 2015 pool-sample ontology of
the EL and DL classification tracks with at most 10,000 logical axioms (`ore.task` in `scripts/ore.py`
gives the input), 2 in parallel, 8 GB and 180 s each, and compare the outputs byte for byte. The
server had 24 hardware threads and other jobs running.

## Results

Against v0.48.0, 326 ontologies run (of 330 listed):

| | count |
|---|---:|
| finished by both, identical output | 290 |
| finished by both, different output | 0 |
| timeout in both | 29 |
| timeout before, finished now | 7 |
| finished before, timeout now | 0 |

- The 7 (5080, 412, 13621, 2377, 3349, 10242: EL; 7052: DL) take 0.15 to 179 s; all agree with ELK,
  or for the inconsistent 7052 with HermiT.
- On the 290 finished by both: 1,715 s to 1,425 s (EL 386 to 222, DL 1,329 to 1,203).
  ore_ont_8641 109 s to 8 s, 14123 39 s to 0.6 s, 10742 25 s to 0.2 s.
- A few were slower in the parallel run; the three worst were run again alone, twice each, and were
  not slower (15793 17 to 18 s before, 13 s now).
- Test executables: same output as v0.48.0; unit tests pass.

Against v0.47.0 with the same method, stopped near the end: 0 different outputs.

One large ontology, on another server with 64 GB (base v0.47.0): ore_ont_14934 (34,600 classes) gave
no answer in 300 s before and takes 56 s now, with a peak of 23 GB and the same 124,472
subsumption pairs as a separate C++ saturation. With 12 GB it runs out of memory.

## What it does and does not show

- The gain is in refuting non-subsumptions and in satisfiability; subsumptions that hold are still
  proved one test at a time.
- Ontologies above 10,000 axioms were not measured apart from the one above.
- The times come from a shared machine; differences under about a third are noise.

## Next

- Certificates for the subsumptions of the saturation (roadmap 3.6).
- A sparse hierarchy in place of the n × n tables.
