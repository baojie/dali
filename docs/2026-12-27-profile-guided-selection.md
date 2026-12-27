# Choosing optimizations by the shape of the ontology: a measurement

Question: the optimizations of v0.36 to v0.47 help some ontologies and, in one case, slowed one down
(DL 6817 with the axiom index, +18%). Would a switch driven by cheap features of the ontology, taken in one
pass over the knowledge base, do better than always using the optimization?

## Tools (no change in behavior)

- `Dali/Profile.lean`: `KB.profile` counts definitions, inclusions, inclusions whose left side is a name or a
  nominal (the ABox), names, roles, role axioms, the size, the widest conjunction, and which constructors
  occur; `isEL` says whether only ⊓, ∃, names and ⊤ occur. `Profile.line` prints them on one line.
- `DALI_ON=profile` prints that line to standard error; `DALI_ON=profile-only` prints it instead of
  classifying. `DALI_OFF=index` switches the axiom index (v0.45.0) off in the same binary, so a run with it and
  a run without it differ in nothing else. The kernel sees the plain definitions (nothing is off); only compiled
  code reads the variables.
- `scripts/onoff-run.sh` times every task with and without an optimization; `scripts/onoff-analysis.py` sums
  it up by feature.

## Method

All 859 distinct ontologies of the three ORE 2015 classification tracks of the sample pool (EL, DL, pure DL), as
classification tasks made by `scripts/ore.py`. One shared server, user CPU seconds, outputs sorted and compared
by checksum. First pass: 60 s wall limit, a task that takes 0.5 s or more is run twice with the index and twice
without (minimum of two). Second pass: the tasks that reached the limit again, 150 s limit, one run with the
index and, if that finished, one without; each process capped at 20 GB. The server was shared and its load varied
from 10 to 38, so single tasks are noisy; read the sums.

## Results

| | tasks |
|---|---:|
| ontologies | 859 |
| finished with and without the index | 467 |
| finished only without it | 1 |
| neither finished in 150 s (or was killed) | 391 |
| different output where both finished | **0** |

Among the 208 tasks that take 1 s or more with both settings: 3992 s with the index, 4635 s without (ratio 0.86).

| Group | tasks | sum ratio (with / without) |
|---|---:|---:|
| EL | 86 | 0.72 |
| not EL | 122 | 0.93 |
| left sides that are names, 90% or more | 120 | 0.74 |
| left sides that are names, under 50% | 43 | 1.00 |
| left sides that are nominals, over 50% | 32 | 0.97 |
| fewer than 5,000 inclusions | 74 | 1.00 |
| 5,000 to 30,000 inclusions | 118 | 0.87 |
| 30,000 inclusions or more | 16 | 0.66 |
| number restrictions | 48 | 1.00 |
| disjunction | 53 | 1.00 |

The index never costs much: 5 of 208 tasks are more than 5% slower with it; the worst is ore_ont_3406
(116 s against 92 s, one run each, under load), the others lose 1.3 s or less, except ore_ont_13035 (77 s against
72 s, 8%).

What a switch could win: always with the index 3992 s; a rule "index when at least half of the inclusions have a
name on the left and there are at least 3,000" 3995 s; the best choice per task, chosen after the fact, 3945 s.
So even a perfect switch is 1.2% better than always using the index. **A feature switch for the index is not
worth its code**; the index stays on. Note
[the rejected note](note/rejected/2026-12-27-feature-switch-for-the-index.md).

## What this does and does not say

- It says that the gain of the index follows the features one would expect (many inclusions with a name on the
  left, EL), and that where it does not help, it does not hurt either. The slowdown of DL 6817 in v0.45.0 is not
  a pattern of the corpus: no ontology with that signature shows up among the five.
- It does not say anything about optimizations whose cost or gain is more uneven. The index is cheap to build
  and to read. A switch is worth trying where an optimization has a high fixed cost (a table built per
  ontology) or can lose by a large factor: the candidates are the pre-model reuse (v0.38.0) and the batches of
  tests (v0.48.0). `DALI_OFF` is the tool for finding out; each optimization needs a name in `optOff`.
- It covers only the 468 ontologies that finish within 150 s. The 391 that do not are the interesting ones for
  speed, but with no measurement of both settings they say nothing about the switch.
- 31 second-pass runs left no time line (killed by the 20 GB cap or crashed), counted as not finished.

## Toward learned choice

The table (features and the time of each setting, per ontology) is the training set a learned selector would
need; a decision tree over these features is the first thing to try if an optimization with an uneven effect
turns up. Whatever it chooses changes the order or the choice of the search, never the checker, so a wrong
choice makes the answer slower, not wrong.
