# Compact models for existential inclusions (v0.65.0)

## Question and method

Can a checked graph separate the names before the edge closure consumes
the time budget? The [earlier profiles](2026-12-31-blocking-refresh.md)
pointed to saturation on five ORE 2015 classification tasks. Two have
only single-role existentials. One more has atomic inclusions and two
inverse roles after the assertion split. See the [construction and
alternatives](../note/implemented/2026-12-31-compact-existentials.md).

Build `daliowl` with Lean 4.36 at 2fc2a30 and with both constructions.
Convert each ontology once with `scripts/ore.py`'s `task`. Feed the same
JSON to each binary on a shared 64-core CPU server, one Lean thread,
12 GiB per process, no swap, 200 seconds, `DALI_ON=trace`. Run the new
binary then the baseline for each input in turn alongside six workers
on smaller inputs. Wall time includes reading JSON and writing TSV,
excluding conversion and reference comparisons.

## Target results

| ORE ID | v0.64.1 | v0.65.0 | Nonempty rows | HermiT comparison |
|---|---:|---:|---:|---|
| 8737 | timeout | 11.55 s | 0 | unavailable |
| 16744 | timeout | 14.27 s | 0 | unavailable |
| 14742 | timeout | 3.94 s | 934,639 | exact |

All three classification runs returned zero unknowns and used zero
tableau subsumption tests. For 14742 the original assertion split
succeeded. The checked atomic certificate supplied 75,150 answers
directly, with more obtained through the hierarchy. Remove blank lines,
apply `LC_ALL=C sort -u` to both outputs, and check both `comm -23`
and `comm -13` against the HermiT reference. Both differences were empty.

On 8737 and 16744 HermiT with a 10 GiB heap did not finish in 200 s.
Partial output was excluded. A separate scan of the JSON verified that
all 2,544,786 and 3,137,899 class axioms respectively have form
A ⊑ ∃r.B with the same role and both endpoints among the requested
names. The six role axioms in each use inclusion, inverse, transitivity
and composition. An independent explanation for the empty outputs is
to interpret every role as the full relation, give every name one
common element and a distinct private element, and add an unlabeled
element. Then no name is empty or subsumes a different name. This is
a structural cross-check, not an external reference result.

## Scope

14572 and 9724 each have 9,966 conjunctions on the left and 674
upper bounds on the right in the normalized input. Neither construction
covers them. Investigate propagation through existential restrictions
separately. Any counterexample must still pass the complete graph check.

## Regression checks

On ORE 2015 classification inputs up to 10,000 logical axioms, alternate
the order of the binaries, 180 seconds each. Compare EL with ELK and DL
with HermiT, checking shared inputs once with ELK. All 325 distinct inputs
kept the same status. Both versions passed 165/165 EL and 147/165 DL.
DL also had 13 timeouts, four unsupported inputs and one partial result.
There were no wrong answers. The difference from the earlier 148 DL
passes was 7320, previously 179.28 s and now a timeout in both versions.
In a separate reverse-order run both passed, new in 178.287 s and old
in 177.676 s. The main counts exclude the retry.

The four random baselines stayed at 2691/309/0, 2698/302/0, 2793/200/7
and 2518/464/18. SHOQ gave 2610/390 with zero disagreements. KRSS
passed five and DIG gave 45/0/3/1. All 76 Python tests passed. The
16 theorem audits used only propext, Classical.choice and Quot.sound.
Both editions of the notes and the lecture 11 slides compiled.
