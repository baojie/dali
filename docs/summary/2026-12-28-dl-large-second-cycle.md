# Summary: DL above 10,000 axioms, second cycle: the satisfiability phase (v0.61.0)

## Question

The largest group of the large DL timeouts stops in the satisfiability tests of single names (56 of
119 after v0.59.0). Where does the time go?

## Profile

ore_ont_5566 (105,919 names): 81 % of samples in the search, about 10 % in the model check, 8 % in
pruning. Group tests of 32 names took 10 ms while their graph had about 50 nodes and 830 ms at 180
nodes (ore_ont_10006).

## Reflection

The first explanation, that cost grows faster than the group, led to a controller of the group size.
It was only part of the story: two controllers were built and dropped because they helped one family
and hurt the other, and the node count does not predict the cost. Profiling the slow groups then found
a loop in the chain rule, whose removal gained 13 % there, far less than its share of the samples in
one window had suggested. The ∀ rule (36 % of samples after the fix) is next.

## Changes

Probed group size (`note/implemented/2026-12-28-probed-group-size.md`) and the chain rule
(`2026-12-28-chain-rule-ends.md`).

## Results

Against v0.59.2, the two builds run at the same time on a shared 128-core server:

| | v0.59.2 | candidate |
|---|---:|---:|
| 119 large DL timeouts of v0.52.0, classified within 200 s | 19 | 21 |
| time over the 19 both classify | 546 s | 452 s |
| DL up to 10,000 axioms, 180 s: passed | 119 | 119 |
| time over those 119 | 3,048 s | 3,095 s |

None lost in either set; answers checked against HermiT agree. The one outlier up to 10,000 axioms
(ore_ont_3114, 124 s to 156 s in the paired run) took 115 s and 117 s when rerun alone. Suites,
random-test counts and axioms are unchanged on the code merged with v0.60.0; the paired runs were made
before that merge, which changes only the EL model.

The set up to 10,000 axioms was compared here with HermiT answers for the whole track, so its
pass counts are not comparable with the first cycle, where fewer references were linked.

## Next

The ∀ and domain rules scan the labels of all neighbors at every step: keep per node what was already
propagated, or ids for concepts (L1). Then caching of node labels between tests (D6).
