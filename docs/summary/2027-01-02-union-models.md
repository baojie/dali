# Nearly Horn classification at v0.71.0

Use the [historical roster](../note/implemented/2026-12-29-hybrid-horn-classification.md).
Of the 14 entries, 1685 already finished at v0.62.0 but HermiT rejected
its literal. Keep the remaining 13 as a fixed set. The [full run](2027-01-02-ore-full.md)
shows that 15635 already passed at v0.70.0. Compare v0.70.0 and v0.71.0
with Lean 4.36.0, ore.task JSON, DALI_ON=trace, 200 s, one Lean thread,
12 GiB per process and no swap. Run up to 13 inputs concurrently.
These are diagnostic runs under varying load.

## Which disjunctions matter?

On 1508 the two original projections failed opposite directions
of a union definition. Processing just the remaining GCIs missed
definitions. Splitting one level still failed on B ⊔ (C ⊔ D).
[Recursive splitting](../note/implemented/2027-01-02-union-models.md)
produced two accepted models. The unrestricted prototype finished
in 70.83 seconds. On 14897 and 9684 it also supplied two additional
models, but both inputs still stalled in the first 64 names. Keep
the narrower proposal without inverse roles or existing seeds.

## Results

| Input | v0.70.0 | v0.71.0 | Check |
|---|---:|---:|---|
| 1508 | timeout | 75.01 s | 92,922 unique rows, both differences empty against HermiT |
| 15635 | 97.86 s | 115.15 s | Both outputs byte-identical to the checked full run |

On 1508 the new search used one satisfiability test, 11,660 hits,
14 subsumption tests, two models and 16,943 certificate answers.
No unknowns. On 15635 the assertion split already succeeds by unfolding.
The runs overlapped different background workloads, including the
small regression on the candidate. Avoid inferring a timing trend.

Eleven inputs timed out on both builds. The v0.70.0 trace suggests
three next investigations.

* 1445, 14684 and 7584 have only 88 names including top and bottom.
  Inspect the slow individual tests with datatype ranges.
* 14897 and 9684 already accept the unfolded abstraction. Inspect the
  names absent from all checked models after the assertion split.
* 10929, 16542, 16632, 2504, 3816 and 6446 have no initial EL model.
  The trace on 16632 stopped before a pre-model result. On 16542,
  2504 and 3816 the top test alone took 76, 95 and 36 seconds.

The regression for a nested union checks that accepted models can
separate the defined class from each endpoint. Random counts were
unchanged, nine axiom reports used only propext, Classical.choice and
Quot.sound, and 76 Python tests passed. English and Chinese notes,
syllabi and lecture 13 slides built.

On the small EL/DL set at 180 s with 20 workers, both versions
completed 308 inputs with 307 in common. All common stdout digests
agreed. Each had 13 timeouts and four missing unsupported tasks.
7052 timed out only on the candidate, 9540 only on the parent.
Repeat those four runs concurrently with trace and a 360 s limit.
Both outputs matched byte for byte on each input. Times were 151.72
and 153.49 s on 7052, 155.85 and 157.22 s on 9540, parent first.
