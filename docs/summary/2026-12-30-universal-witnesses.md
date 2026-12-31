# Universal restrictions and ORE 12012 (v0.64.0)

## Question

Could a checked graph retain the sources that the restricted proposal
in v0.63.0 (56af485) dropped? On 12012 the first proposal violated
a universal restriction on role n78 (interned name). The fallback graph
had 24,787 nodes. Phase 1 was still testing names at 200 s.

## Method and result

Build both versions with Lean 4.36.0 on one 32-thread CPU workstation.
Make one JSON input with `scripts/ore.py`'s `task` on ore_ont_12012.owl.
Run the two `daliowl` binaries successively with `DALI_ON=trace`, one
Lean thread per worker, 12 GiB per scope, no swap and a 200 s limit.
Use four concurrent pairs including the regression below, alternating
the order by input. Time the subprocess through TSV output. Conversion
and reference comparison are outside the timed region.

The new version ran first and completed in 24.600 s. The baseline timed
out at 200 s. After removing empty lines and sorting both TSV files
with `LC_ALL=C sort -u`, `comm -23` and `comm -13` against HermiT both
gave empty differences. There were 338,043 distinct lines. The checker
accepted a graph of 41,837 nodes. There was one satisfiability test,
41,718 cache hits, no subsumption tests and no unknown answers.

## Which change helped?

The model change by itself finished in 24.26 s in an earlier run.
The 95,706 inclusions include 3,520 universals on named sources and
103 on top. All 103 existential left sides have top fillers. The writer
therefore has no existential with a conjunction to request on this input.
Both versions indexed 421,477 certificate facts. The gain here is from
the graph. The new proof rule is exercised separately by tests that
require a joint filler, in both premise orders. Mismatched sources and
roles are rejected. No completeness conclusion follows for arbitrary
Horn-SHIQ ontologies. See the [implemented step](../note/implemented/2026-12-30-universal-witnesses.md).

## Regression and timing variation

Use the EL and DL classification lists up to 10,000 logical axioms,
180 s per worker, four concurrent pairs, and tracing off. ELK and
HermiT are the respective references. Inputs shared by the two lists
ran once using ELK. EL passed 165/165 in both versions. DL passed
145/165 then 144/165. Each version had four unsupported inputs and
one partial answer. There were no disagreements.

Only 10908 crossed the cutoff between versions. Keep the raw counts
above. Run the same binaries alone in reverse order at 360 s with
tracing enabled for 10908. Times in seconds follow in version order.

| Input | Batch v0.63.0 | Batch v0.64.0 | Alone v0.63.0 | Alone v0.64.0 |
|---|---:|---:|---:|---:|
| DL 10908 | 141.621 | timeout at 180 | 182.629 | 142.779 |
| EL 10749 | 177.182 | 171.359 | 125.855 | 137.228 |

Both isolated runs of 10908 matched the reference. The same old binary
varied by 41.008 s and the new one by at least 37.221 s. The direction
of the cutoff crossing reversed. Four-way batch times near the limit
are variable enough that we do not count this as a reproducible loss.
Order, load and tracing changed together. Neither trace used an EL model.
Both indexed 7,385 certificate facts and the group counts were 53 and 55.
The two runs of 10749 alone also passed, with tracing off.

Why did the [v0.63.0 release](2026-12-30-functional-witnesses.md) report
146 DL passes? Comparing all 165 outcomes for v0.63.0 identifies exactly
one difference, ore_ont_7052. It passed in 160.476 s in the earlier
12-pair server run and timed out at 180 s in both versions on this
workstation. That explains the baseline difference independently of
10908, which passed both v0.63.0 batches.

The four random baselines were 2691/309/0, 2698/302/0, 2793/200/7
and 2518/464/18. SHOQ gave 2610/390 with zero disagreements. KRSS
passed five. DIG was 45/0/3/1. All 76 Python tests passed. The 16
axiom checks including `ELCert.check_sound` showed only propext,
Classical.choice and Quot.sound. Both editions of the lecture notes
and the two lecture 13 slide decks built.
