# ORE 4572 with functional data properties

## Question and reproduction

Can separate subjects and indexed literal checks handle the last
large assertion set from the [previous experiment](2027-01-01-shared-individuals.md)?
Build daliowl with Lean 4.36.0 on the same shared 64-core CPU server.
Run the cached classification JSON for 4572 with DALI_ON=trace, one
Lean thread, 12 GiB and no swap, 200 s including TSV output. Compare
against v0.68.0 (ab4ccf9). Runs were separate under varying load.

## Results

The parent timed out at 200 s after the negative EL model marker. Its type search
returned unknown. The new proposal passed the full check with 112,390
nodes for 32,990 individuals. The TBox classification used a separate
70-node model. Total time was 4.53 s with two satisfiability tests,
zero subsumption tests and zero unknowns. HermiT with a 9 GiB heap
completed within 300 s. After removing blank lines and applying
LC_ALL=C sort -u, both comm -23 and comm -13 were empty for 31 rows.

In the first trial the split succeeded but checking the seed took the
rest of the 200 s budget. GDB samples showed extensionW evaluating a
cardinality restriction. Filtering the seed by the valueless condition
first gave a completion in 7.31 s. The final version shares the value
table across inclusions. These are individual observations, not an
estimate of the effect of the table alone. See the
[design and proofs](../note/implemented/2027-01-01-indexed-literals.md).

## Validation

All eighteen other gains from the previous assertion experiment still
completed at 200 s with zero unknowns and matched HermiT in both
directions by the same procedure. Tests cover functional data values,
a duplicated value and a false assertion. Random counts remained
2691/309/0, 2698/302/0, 2793/200/7 and 2518/464/18. SHOQ was 2610/390
with zero disagreement. KRSS passed five. DIG passed 45 with three
unknown and one unsupported. All 76 Python tests passed.

The nine main audits and five additional audits (checkVals_fast,
atValue_eq, assertsRef_eq_assertsFast, holdsRowB_eq and inclLocal_sound
in Dali.Graph) showed only propext, Classical.choice and Quot.sound.
Both editions of the notes and lecture 12 slides compiled. On the EL
and DL lists through 10,000 logical axioms the parent and candidate
gave identical stdout digests for 308 completions and timed out on
the same 13 at 180 s. Use 12 workers on the parent, 20 on the candidate
with earlier slow cases first. Four uncached inputs failed conversion
on retry (rdfs:Literal on 15516 and 2669, top data property on 6934
and DLSafeRule on 10860).

## Follow-up on 14572 and 9724

For the remaining pair, take ten GDB stacks each, starting at 160 s
and continuing at three-second intervals, with the same worker limits.
All twenty were still in the first satisfiability batch in searchLearn,
findAwake and scanC. The transitive superrole loop (specialization 37
in this build) appeared in eight and ten respectively. Next test a
per-direction index of applicable transitive roles, preserving order.
