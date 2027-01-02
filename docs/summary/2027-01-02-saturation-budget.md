# Why 9835 ran out of memory after v0.61.1

Use the same ore.task JSON as the [full comparison](2027-01-02-ore-full.md),
Lean 4.36.0, DALI_ON=trace, LEAN_NUM_THREADS=1, 180 seconds, separate
12 GiB scopes without swap. Run four released binaries concurrently.
Read memory.peak every 200 ms and check the scope journal on termination.
All four read 131,938 inclusions and extracted 17,946 definitions.

v0.61.1 reached the first satisfiability batch with 768,971 certificate
facts. The hybrid proposal introduced in v0.62.0 now runs on an EL
projection of this non-EL input. v0.62.0, v0.70.0 and v0.71.0 each
hit the memory limit after preparation and before reporting an EL model.
The journal confirmed an OOM kill in all three cases at 74–76 seconds.
This resolves the ambiguous empty timing files from the full comparison.

Take twelve GDB samples on v0.71.0, starting at 19 seconds, two seconds
apart. All twelve contain EL.saturate and EL.onEdge. In a separate build
print cumulative queue lengths and the edge cursor every 250,000 iterations.
There are 80,454 normalized contexts. The input includes 28 transitivity
axioms and three inverse pairs.

| Iterations | Label facts | Edges generated | Edges processed |
|---:|---:|---:|---:|
| 2,000,000 | 1,848,651 | 2,151,132 | 151,349 |
| 2,250,000 | 1,966,622 | 6,638,642 | 283,378 |
| 2,500,000 | 2,061,161 | 20,408,086 | 438,839 |
| 2,750,000 | 2,131,471 | 43,778,755 | 619,936 |

Every new edge occupies the queue and the successor and predecessor
indexes. The work already exceeded the 20 million iteration budget
by the third row. Processing more edges expanded the queue further.
The [early exit](../note/implemented/2027-01-02-saturation-budget.md)
detects this before the queues exhaust memory.

## Verification

v0.61.1 timed out at 180 s with a 0.83 GiB peak. The v0.71.1
candidate and a separate trial build with the same guard reached
the tableau with the same 768,971 certificate facts. Peak usage was
3.13 and 3.15 GiB respectively. Both timed out at 180 s. The memory
regression is fixed for this example. The remaining bottleneck is
phase 1, with individual satisfiability tests taking several seconds.

The exact fuel boundary test passed. Random results were unchanged,
nine axiom reports used only propext, Classical.choice and Quot.sound,
76 Python tests passed, and both editions of the notes, syllabus and
lecture 13 slides built. On 1508 the candidate took 69.09 s and all
92,922 rows matched HermiT. On 14572 and 9724 it still timed out at
200 s.

At 180 s with 20 workers on the small EL/DL set, the patch reproduced
all 308 completed stdout digests and finished 7052 and 10594 as well.
Eleven timed out and four were unsupported. The two extra digests match
parent retries and both match HermiT after sorting and deduplication.
The [previous retry](2027-01-02-union-models.md) covered 7052. On 10594
with a 360 s limit the parent and patch took 176.31 and 179.27 s.
Treat these two cutoff crossings as timing variability.
