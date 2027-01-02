# Transitive superrole scans on 14572 and 9724

Compare v0.69.0 (also the Lean sources at 019f2a9) with v0.70.0,
one Lean thread per worker, 12 GiB, swap disabled. Use the same
classification JSON and DALI_ON=trace as in the [previous profile](2027-01-01-indexed-literals.md).
Repeat the ten GDB samples per input at 160, 163, …, 187 seconds.
The new build still spent 20/20 samples in searchLearn, 18 in findAwake
and 16 in scanC. Both inputs still had 13,806 nodes in the accepted
restricted model, 499,982 certificate facts and 23,138 names.

For a fixed amount of search, instrument both builds temporarily.
In searchLearn before calling the finder, log the remaining fuel n
and graph size whenever n is divisible by 100. Timestamp stderr with
a monotonic clock from the first p1 progress line. Branches can reuse
a fuel value, so compare first arrivals and check the ordered sequence
of pairs too. Run the four workers concurrently for 245 s each.

| Input | Seconds to n = 80000, parent | Indexed | Matching prefix (all parent samples) |
|---|---:|---:|---:|
| 14572 | 57.540 | 9.620 | 258 |
| 9724 | 55.793 | 9.762 | 282 |

Neither classification finished. HermiT had also timed out at 300 s.
This is a speedup in search, with no claim of a new checked answer.
Next inspect the remaining per-restriction scans and the time spent
building the certificate before p1.

The new regression checks both directions with a superrole order
different from the inclusion order. Randomized counts were unchanged,
76 Python tests passed and nine axiom reports used only the usual
propext, Classical.choice and Quot.sound. Both editions of the notes,
syllabus and lecture 5 slides built.

On the EL and DL lists up to 10,000 logical axioms at 180 s, all 308
completed stdout digests matched the parent, including the partial
answer. The same 13 timed out and four were unsupported.
