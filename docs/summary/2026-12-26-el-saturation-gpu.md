# Summary: EL saturation on GPU and CPU

The written assessment with a small measurement that the roadmap asks for (GPU acceleration).

## Question and baseline

Dali's search does not fit a GPU, but EL saturation is a set of bit operations. Does a GPU help there,
and would saturation help Dali at all?

Baseline: Dali after the `KB.define` change (v0.44.0 plus `docs/summary/2026-12-26-define-index.md`).

## How to reproduce

`2026-12-26-el-saturation-gpu/`: `build.sh` (g++, nvcc 12.8), then `DALIOWL=... run.sh task.json...`.
Three implementations of one closure, all outside Dali and unproved:

- `cpu-sparse`: ELK-style queue of new facts over hash sets, one thread;
- `cpu-bitset`: every rule as "OR one bit vector (or the AND of two) into another, if a guard bit is set";
- `gpu`: the same rules, one CUDA thread per rule, on one RTX 4090 D (about 26 GB free).

Inputs: the 8 pure-EL tasks of the profiled ORE 2015 sample and 6 ontologies of the EL track with 31
thousand to 3.1 million logical axioms. Shared 128-CPU virtual machine, load average about 180
during the repeated runs, so CPU times carry noise.

## Results

The three implementations give the same number of pairs and the same hash on every ontology they ran.
On 9 ontologies the named subsumptions equal Dali's output pair by pair.

Seconds, median of 3. GPU time is upload, fixpoint and download; creating the CUDA context adds about
0.3 s once per process. `n` concept names, `m` existential edges.

| ontology | n | m | rules | cpu-sparse | cpu-bitset | gpu |
|---|---:|---:|---:|---:|---:|---:|
| el-13578 | 1193 | 368 | 137483 | 0.003 | 0.002 | 0.001 |
| el-1493 | 6586 | 0 | 6585 | 0.012 | 0.002 | 0.003 |
| el-15793 | 13863 | 6895 | 13939 | 0.006 | 0.025 | 0.014 |
| el-2129 | 17751 | 3575 | 4551086 | 0.070 | 0.086 | 0.021 |
| el-3313 | 2937 | 114 | 3467 | 0.002 | 0.000 | 0.001 |
| el-4655 | 4360 | 1508 | 5910 | 0.003 | 0.001 | 0.002 |
| el-8864 | 20732 | 3193 | 4767330 | 0.107 | 0.078 | 0.024 |
| el-9612 | 9160 | 2220 | 4496037 | 0.005 | 0.086 | 0.010 |
| ore_ont_2105 | 7226 | 1855 | 33070 | 0.009 | 0.005 | 0.003 |
| ore_ont_14934 | 35033 | 3382 | 90501 | 0.054 | 0.104 | 0.051 |
| ore_ont_5927 | 78979 | 20629 | 68611278 | 1.31 | 2.29 | 0.51 |
| ore_ont_5760 | 182828 | 88143 | 424232 | 0.60 | 3.03 | 2.87 |
| ore_ont_15059 | 142886 | 136062 | 3273961 | 1.13 | 7.92 | 1.94 |
| ore_ont_1012 | 533880 | 275643 | 1284900 | 4.63 | needs 54 GB | does not fit |

Dali on the same inputs (one run each, loaded machine): 3 to 22 s on the 8 sample tasks, 17 s on
ore_ont_2105, and no answer within 300 s on ore_ont_14934.

## What it shows and does not

- **The GPU is not worth it.** Against the better of the two CPU versions it gains at most about 4
  times (el-8864), loses on large sparse ontologies, where the dense matrix costs gigabytes and its
  upload dominates, and does not fit the largest one. The fixpoint itself is fast (at most 0.31 s),
  but the whole CPU computation is seconds at most.
- **Saturation is worth it.** Dali builds and checks about one model per class (for example 6,967 models
  on el-15793). The saturation of an EL TBox is one canonical model that refutes every non-subsumption
  at once. The closure takes milliseconds where Dali takes seconds.
- Not measured: the time to check the canonical model with `Graph.check` (it has one node per name and
  may have many edges), the time to produce proofs for the positive subsumptions, and the speed of
  saturation written in Lean.
- The chain rules are enumerated per pair of fillers, which explains the millions of rules on
  ontologies with a transitive role. A real engine would join them instead.

## Next

EL saturation in Lean (roadmap): an unproved search that yields the canonical model, checked once by
`Graph.check_sound`, and the derivations of the positive subsumptions, checked as proofs. No GPU.
