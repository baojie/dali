# Pending nodes on the 14 P1 timeouts

Use the [triage](2027-01-02-pure-dl-triage.md) JSON inputs, one Lean
worker per process, trace on, 12 GiB and no swap per scope. Launch each
batch of 14 together. Compare elapsed seconds at a common 180 s cutoff,
allowing up to 480 s to observe late completions. Load and adaptive
group sizes vary. Each finished classification has zero unknowns and
its distinct nonempty rows match HermiT in both directions.

| ORE | v0.72.0 | v0.73.0 | rows |
|---:|---:|---:|---:|
| 11696 | 210.32 | 86.64 | 23850 |
| 4958 | 193.08 | 78.52 | 22940 |
| 3357 | 199.47 | 81.72 | 23850 |
| 4210 | 201.86 | 85.99 | 23850 |
| 4834 | 216.42 | 87.41 | 23847 |
| 990 | 194.49 | 89.16 | 23856 |
| 8417 | 186.73 | 87.02 | 24024 |
| 7237 | 226.48 | 81.23 | 22916 |
| 2700 | 210.32 | 89.21 | 23895 |
| 16642 | 234.18 | 93.15 | 24111 |
| 980 | 224.62 | 95.42 | 23883 |
| 14767 | 212.51 | 92.54 | 23857 |
| 7569 | 249.05 | 102.24 | 23973 |
| 7532 | >480 | >180 | — |

The sum of the 13 paired wall times falls by a factor of 2.40.
On 7237, ordered sets alone took 198.55 s. Selective invalidation and
directional domain lookup brought that to 117.14 s in a three-input
trial. A diagnostic search counted 5,841 merges of identical data
values in 166,317 actions including backtracking. Updating forced merges
incrementally brought the 14-way run to 91.39 s before the final chain
changes.

7532 has 1,925 names, two chains and 36 transitive roles, unlike the
3,536-name inputs. A sample at 640/1925 showed repeated path enumeration.
Restricting pending path starts helped the early groups, but the run still
stalled after n874. Later stacks include blocking status refresh and
checked action execution. This is a separate remaining bottleneck.

In the 325-input small EL/DL sweep at 180 s, four inputs were unavailable.
All 308 previous completions retained their output hashes, including
partial results. Eleven more finished. Only 1603 and 2313 timed out.
The build, forced-merge and path tests, axiom audit and 76 Python tests
passed. The Lean random counts matched v0.72.0.
