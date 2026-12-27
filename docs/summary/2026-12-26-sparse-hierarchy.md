# Sparse hierarchy in classification (v0.50.0)

Note: `../note/implemented/2026-12-26-sparse-hierarchy.md`.

## Question and baseline

Does a sparse hierarchy remove the memory limit on large ontologies without changing any answer?
Baseline: v0.49.0 (`16ebe77`).

## How to reproduce

Build `daliowl` at both commits. Classify each ORE 2015 pool-sample ontology of the EL and DL tracks
with at most 10,000 logical axioms (`ore.task` in `scripts/ore.py`), 2 in parallel, 8 GB and 180 s
each, and compare the outputs byte for byte. The large ontology is ore_ont_14934 with a 12 GB cap,
peak memory from `/usr/bin/time`. The server had 24 hardware threads and other jobs running.

## Results

326 ontologies up to 10,000 axioms: 298 finished by both with identical output, 27 timeouts in both,
1 finished only now (10242, which takes about the whole limit and finished in an earlier run of
v0.49.0, so it is not a gain). No different output. Test executables identical, unit tests pass.
Time on the 298: 2,294 s to 2,115 s; not separated from load on the machine.

ore_ont_14934 (34,600 classes):

| | time | peak memory |
|---|---:|---:|
| v0.49.0 | killed at the 12 GB cap after 51 s | above 12 GB |
| v0.50.0 | 11 s | 177 MB |

Its 124,472 subsumption pairs equal ELK's.

## What it does and does not show

- One large ontology was measured. The full tracks above 10,000 axioms were not run.
- Reading the input and the other parts of the reasoner were not measured apart.

## Next

- Run the failing ontologies above 10,000 axioms and time them by phase.
- Certificates for the subsumptions of the EL saturation.
