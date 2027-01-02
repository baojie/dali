# Pure DL classification triage at v0.70.0 and v0.71.1

**Start with phase 1.** HermiT finished 57 of the 103 inputs that timed
out in Dali v0.71.1. Of those 57, **45** were still in satisfiability
testing. Within this group, 41 of the 45 had at most 100,000 logical
axioms. Large inputs alone do not explain the gap.

## Three targets for the next experiments

Rank timeout stages by the product of group size N and
the number H that HermiT completed in 180 seconds. If H is expressed
as a fraction instead, N × (H/N) gives the same top three in this order.
The scores prioritize experiments. They do not predict gains.

| Rank | Stage | N | H | N × H | One experiment |
|---|---|---:|---:|---:|---|
| 1 | Phase 1, satisfiability | 69 | 45 | 3105 | Cache the eligible named neighbors of each at-most restriction for `nnStep`, invalidating on label, edge, root, inequality and merge changes, starting with 13581. |
| 2 | Pre-model search | 20 | 6 | 120 | Give the pre-model a smaller speculative step budget and measure whether falling back earlier reduces total time on 7014, 15692 and 16632. |
| 3 | Phase 2, subsumption | 5 | 5 | 25 | On 8294 and 9890, order candidate tests by how many remaining pairs a shared counterexample could eliminate, retaining the existing checked-model refinement. |

The proposals affect search only. Keep step replay and full model checks.
Any checker change requires a proof. The [roadmap](../2026-12-24-roadmap.md)
§3.6 calls for measurement before implementation. No reasoner changes
were made in this round.

## Accounting

| Build | Inputs | Checked passes | Unsupported | Partial | Timeout | Memory kill | Complete, no reference | Disagreements |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| v0.70.0 (fa2c02a) | 306 | 194 | 5 | 0 | 101 | 1 | 5 | 0 |
| v0.71.1 (b079402) | 306 | 193 | 5 | 0 | 103 | 0 | 5 | 0 |

Use the [original timed run](2027-01-02-ore-full.md) for the old row.
Its interrupted 9835 was subsequently [confirmed as an OOM kill](2027-01-02-saturation-budget.md).
The 113 current nonpasses exclude 1508, which now
passes in 122.58 s, and include 9534 and 3282. The 192 common passes and
all five unverified completions had matching normalized output digests
across versions. 9835 now reaches phase 1. Treat these as diagnostic
runs at different loads. Use paired timings to estimate speed changes.

## Protocol and interpretation

* ORE 2015 `pure_dl/classification`, 306 entries. Use the original
  `ore.task` conversions. The reader did not change between these tags.
  Axiom counts below are the track metadata field `logical_axiom_count`,
  before normalization. The five conversion failures have no Lean trace.
* On the same server (128 logical CPUs visible) use Lean 4.36.0, `lake build daliowl`,
  `DALI_ON=trace`, one Lean thread, 180 s, 12 GiB per process, no swap.
  Time JSON input through TSV output, excluding conversion. Run the
  original nonpasses first, then the rest in track order, up to 32 Dali
  workers. Replay the 101 old timeouts separately with tracing and up
  to 20 workers. The original run did not save those phase traces.
* Run HermiT on all 306 original OWL inputs with `scripts/Reference.java`
  on the same server, 180 s including loading and output, 12 GiB per scope,
  9 GiB Java heap, two active processors per JVM, up to 16 workers.
  Jobs overlapped with Dali and profiling. HermiT finished 252, timed
  out on 52 and rejected two inputs. A completion here means a full
  hierarchy was emitted. It does not independently validate a missing
  Dali answer.
* Compare SHA-256 of nonblank lines sorted uniquely in the C locale.
  Use the earlier HermiT references with a 600 s allowance where available,
  and the fresh result for 1508. All 191 inputs completed by both in 180 s agreed.
  Dali also matched the prior references on 12208 and 14742, where the
  180 s HermiT run timed out. The five unchecked completions are excluded.

All 101 old timeouts timed out again in the trace replay. Of 100 inputs
that timed out in both versions, 88 ended in the same interval. In
particular, **60 stayed in P1, and HermiT finished 43 of those 60**.
The two P2 groups have the same size but only three common IDs. All
three are sampled below. Across the five
unsupported inputs, HermiT completed four. Reader support is outside
the timeout ranking.

### Two cutoff crossings

Retry the two new timeouts with trace and a 360 s cap, one pair per
input in parallel. Run v0.70.0 first on 9534 and v0.71.1 first on 3282.
All four outputs matched HermiT. Retain the first counts above. The
retries do not establish a reproducible loss.

| ID | Original v0.70.0 (s) | First v0.71.1 | Retry v0.70.0 (s) | Retry v0.71.1 (s) |
|---|---:|---|---:|---:|
| 9534 | 151.83 | Timeout | 143.86 | 141.99 |
| 3282 | 168.85 | Timeout | 156.30 | 160.10 |

## Timeouts by last trace

Use the next operation after a completed milestone in `Dali/Classify.lean`.
For example, `EL model: false` precedes the pre-model attempt.
`pre-model: false` precedes certificate construction. The intervals
can include setup and checks. The table uses one terminal interval per
timeout. H counts fresh same-server HermiT completions in that row.

| Stage | Last trace marker | v0.70.0 replay | H | v0.71.1 | H |
|---|---|---:|---:|---:|---:|
| Prep | Read or define | 0 | 0 | 0 | 0 |
| Abs | Abstraction in progress | 0 | 0 | 0 | 0 |
| Cons | Consistency tableau next | 3 | 1 | 3 | 1 |
| EL | Prepared or hybrid proposal | 7 | 0 | 3 | 0 |
| Pre | EL model result | 18 | 4 | 20 | 6 |
| Cert | Pre-model result | 4 | 0 | 3 | 0 |
| P1 | P1 progress or slow satisfiability test | 64 | 46 | 69 | 45 |
| P2 | P1 done, P2 progress or slow subsumption test | 5 | 5 | 5 | 5 |

No timeout ended in reading, definition extraction, abstraction or output.
An earlier successful split still counts in the stage reached afterward.
P1 reports every 64 names. Of 69 P1 timeouts, 41 had no progress report
beyond zero (25 HermiT completions) and 28 reached at least 64 (20 HermiT
completions). A zero marker does not imply that even the first test failed
to finish. P2 reports every 128 rows.

## What the stacks show

Run v0.71.1 separately under GDB on 23 selected inputs, including
examples from all six occupied stages. Interrupt after 125 seconds
and then after each additional four seconds of execution, 12 samples
per input (276 total), with the same thread and memory limits.
Capture the last trace line and up to 52 frames per thread. Count a
function once per sample containing its frame, including specialized
loops in `EL.onEdge`. Counts can overlap. The sample is purposive,
not a time estimate for the entire track.

| Stage in the timed run | ORE IDs | Stack observations |
|---|---|---|
| P1, early | 13581, 12723, 14897, 5857 | `searchLearn` 48/48, `findAwake` 45/48. On 13581, `nnStep` 5/12. On 12723, `FState.refresh` and `findBlocker` each 5/12. |
| P1, later | 15226, 15733 | `searchLearn` 24/24, `findAwake` 23/24. During sampling 15226 advanced from 18,880 to 23,104 names. |
| P1, different replay stage | 7237 | All 12 samples were still in the pre-model, with `scanC.go` in 7. |
| Pre | 7014, 15692, 16632, 3917 | `searchLearn` 48/48, `findAwake` 45/48, `scanC.go` 16/48, `FState.refresh` 14/48. |
| Pre, mixed replay | 9899 | Seven samples in the pre-model and five in P1. All 12 contained `findAwake`. |
| P2 | 8294, 9890, 2302 | `searchLearn` 32/36, `findAwake` 23/36. On 2302, `falseIn` 6/12. |
| EL | 7914, 7581 | On 7914, `EL.saturate` and `EL.onEdge` 12/12. On 7581, `Graph.checkLocal` and `Graph.inclLocal` 12/12, including `Graph.holdsRowB` 9/12. |
| Cert | 14572, 10140, 2738 | `ELBuild.step` 10/12 on 14572, including `linkStep` 6/12. On 10140, eight samples in `ELBuild.step`, four in P1. On 2738 the replay was still in hybrid construction for 11 samples, with `EL.saturate` in ten. |
| Cons | 11196, 15695, 5059 | The first two had `FState.refresh`, `CG.statusAt` and `findBlocker` in 24/24. On 5059, `findAwake` 7/12 and `exec` with `Why.ok` and `CG.has` 5/12. |

A progress line cannot attribute all 180 seconds to one function.
In particular, 14572 reached phase 1 in the [earlier profile](2027-01-02-transitive-superroles.md).
In P2 the starting candidate count alone is a poor proxy for tests.
2302 started with 587,698 candidates but reported seven tests at row
8,448. By contrast 8294 started with 29,467 and reported 933 tests at
row 512. Both were still performing search in the sampled run.

## Input ledger

These 114 distinct IDs cover the union of both nonpass sets. Each ID
is the number in `ore_ont_ID.owl`. Ax is the logical axiom count.
The old column gives the stage of the v0.70.0 timeout replay or the
original outcome. Section headings give the v0.71.1 outcome.
The HermiT column gives seconds for a successful run, T for timeout,
E for an exception. Counts in headings refer to this 180 s comparison.
For P1 and P2, progress is the last reported name or row cursor over
the total, not an exact count at termination.

### Phase 1, before the 64-name marker (41, H = 25)

| ID | Ax | v0.70.0 | HermiT | v0.71.1 detail |
|---:|---:|---|---:|---|
| 11554 | 902 | P1 | 3.98 s | 0/97 |
| 13581 | 960 | P1 | 0.68 s | 0/88 (slow test) |
| 1445 | 970 | P1 | 0.83 s | 0/88 |
| 14684 | 970 | P1 | 0.84 s | 0/88 |
| 7584 | 983 | P1 | 1.14 s | 0/88 |
| 3262 | 1,252 | P1 | T | 0/157 (slow test) |
| 6298 | 1,263 | P1 | 3.11 s | 0/122 |
| 8273 | 1,862 | P1 | 9.28 s | 0/318 |
| 6446 | 1,879 | P1 | 0.74 s | 0/35 (slow test) |
| 9786 | 2,131 | P1 | 3.00 s | 0/1289 (slow test) |
| 12723 | 2,312 | P1 | 2.74 s | 0/1407 |
| 15526 | 2,356 | P1 | 3.53 s | 0/1430 |
| 13219 | 3,119 | P1 | 1.46 s | 0/93 (slow test) |
| 16666 | 10,384 | P1 | T | 0/3791 (slow test) |
| 2792 | 10,737 | P1 | T | 0/3830 (slow test) |
| 443 | 11,289 | P1 | 1.11 s | 0/40 (slow test) |
| 10754 | 12,261 | P1 | 6.72 s | 0/130 (slow test) |
| 15288 | 12,882 | P1 | 1.26 s | 0/40 (slow test) |
| 12174 | 13,505 | P1 | 1.37 s | 0/248 (slow test) |
| 11629 | 14,725 | P1 | T | 0/6359 |
| 9855 | 14,732 | P1 | T | 0/6363 |
| 6132 | 15,622 | P1 | 2.46 s | 0/403 |
| 5548 | 15,815 | P1 | T | 0/8223 |
| 7712 | 17,743 | P1 | 65.33 s | 0/5786 (slow test) |
| 9151 | 28,657 | P1 | T | 0/7648 |
| 11695 | 37,753 | EL | T | 0/11788 |
| 16542 | 40,482 | P1 | T | 0/2623 |
| 14897 | 60,111 | P1 | 10.85 s | 0/4276 |
| 9684 | 64,693 | P1 | 10.42 s | 0/4445 |
| 5753 | 96,107 | P1 | 7.02 s | 0/33 |
| 3816 | 97,605 | P1 | 3.15 s | 0/348 (slow test) |
| 16680 | 112,255 | P1 | T | 0/32728 (slow test) |
| 9835 | 114,139 | OOM | T | 0/46249 |
| 12993 | 127,769 | P1 | 45.24 s | 0/91229 |
| 14817 | 155,724 | EL | T | 0/58366 |
| 9791 | 155,789 | EL | T | 0/58389 |
| 13229 | 155,789 | EL | T | 0/58389 |
| 5162 | 155,792 | EL | T | 0/58391 |
| 2504 | 159,997 | P1 | 13.92 s | 0/9464 |
| 15418 | 264,411 | P1 | T | 0/65416 |
| 5857 | 858,591 | P1 | 122.11 s | 0/66047 (slow test) |

### Phase 1, at or beyond 64 names (28, H = 20)

| ID | Ax | v0.70.0 | HermiT | v0.71.1 detail |
|---:|---:|---|---:|---|
| 7532 | 3,097 | P1 | 3.01 s | 832/1925 |
| 11696 | 6,705 | P1 | 43.38 s | 2176/3536 |
| 4958 | 6,708 | P2 | 29.85 s | 2880/3536 |
| 3357 | 6,714 | P1 | 43.12 s | 2560/3536 |
| 4210 | 6,714 | P2 | 39.16 s | 1600/3536 |
| 4834 | 6,717 | P1 | 36.05 s | 1344/3536 |
| 990 | 6,732 | P1 | 42.20 s | 1856/3544 |
| 8417 | 6,754 | P1 | 36.17 s | 2688/3577 |
| 7237 | 6,770 | P1 | 26.47 s | 1344/3536 |
| 2700 | 6,792 | P1 | 32.55 s | 832/3552 |
| 16642 | 6,858 | P1 | 41.44 s | 768/3597 |
| 980 | 6,882 | P1 | 31.82 s | 2304/3546 |
| 14767 | 6,905 | P1 | 39.01 s | 2240/3541 |
| 7569 | 6,966 | P1 | 34.36 s | 192/3555 |
| 9429 | 10,143 | P1 | T | 320/2638 (slow test) |
| 14551 | 10,502 | P1 | T | 320/2757 |
| 6910 | 16,414 | P1 | 50.72 s | 64/6133 |
| 5438 | 22,363 | P1 | 19.25 s | 448/9735 |
| 10080 | 28,509 | P1 | 149.77 s | 1536/3535 |
| 15733 | 42,596 | P1 | 22.66 s | 320/7804 |
| 13103 | 46,295 | P1 | 139.54 s | 64/15124 (slow test) |
| 6952 | 86,108 | Cert | T | 24384/83038 |
| 13928 | 101,626 | P1 | T | 15360/53087 |
| 15226 | 101,626 | P1 | 157.32 s | 26624/53105 |
| 1938 | 186,692 | P1 | T | 4992/122779 |
| 7729 | 259,122 | P1 | T | 2368/152127 |
| 3575 | 379,688 | P1 | T | 3136/89932 |
| 1673 | 660,341 | P1 | T | 448/186392 (slow test) |

### Pre-model (20, H = 6)

| ID | Ax | v0.70.0 | HermiT | v0.71.1 detail |
|---:|---:|---|---:|---|
| 7014 | 6,769 | Pre | 38.40 s | EL model: false |
| 13674 | 6,851 | Pre | 64.16 s | EL model: false |
| 15692 | 6,954 | Pre | 31.93 s | EL model: false |
| 9899 | 15,814 | P1 | 3.33 s | EL model: false |
| 3917 | 18,728 | Pre | T | EL model: false |
| 3077 | 19,646 | Pre | T | EL model: false |
| 699 | 19,773 | Pre | T | EL model: false |
| 11378 | 20,332 | Pre | T | EL model: false |
| 16632 | 22,834 | Pre | 1.52 s | EL model: false |
| 16315 | 103,494 | Pre | T | EL model: false |
| 10838 | 179,019 | Pre | T | EL model: false |
| 3087 | 190,791 | Pre | T | EL model: false |
| 10929 | 244,350 | P1 | 16.30 s | EL model: false |
| 7557 | 254,214 | Pre | T | EL model: false |
| 1199 | 292,690 | Pre | T | EL model: false |
| 9654 | 611,056 | Pre | T | EL model: false |
| 13647 | 918,686 | Pre | T | EL model: false |
| 4911 | 1,204,403 | Pre | T | EL model: false |
| 7646 | 1,524,588 | Pre | T | EL model: false |
| 7192 | 3,125,651 | Pre | T | EL model: false |

### Phase 2 (5, H = 5)

| ID | Ax | v0.70.0 | HermiT | v0.71.1 detail |
|---:|---:|---|---:|---|
| 9890 | 1,548 | P2 | 6.66 s | 384/629 (slow test) |
| 8294 | 3,569 | P2 | 8.28 s | 512/2770 |
| 9534 | 6,801 | Pass | 46.02 s | 2432/3053 |
| 3282 | 71,290 | Pass | 87.60 s | 11648/38055 |
| 2302 | 89,904 | P2 | 28.71 s | 8448/39028 |

### Consistency (3, H = 1)

| ID | Ax | v0.70.0 | HermiT | v0.71.1 detail |
|---:|---:|---|---:|---|
| 5059 | 36,399 | Cons | 7.63 s | consistency: tableau next |
| 11196 | 47,437 | Cons | T | consistency: tableau next |
| 15695 | 113,465 | Cons | T | consistency: tableau next |

### EL model proposal or check (3, H = 0)

| ID | Ax | v0.70.0 | HermiT | v0.71.1 detail |
|---:|---:|---|---:|---|
| 11553 | 28,760 | EL | T | 12455 names |
| 7914 | 144,081 | EL | T | 17682 names |
| 7581 | 179,718 | Cert | T | 72991 names |

### Certificate interval (3, H = 0)

| ID | Ax | v0.70.0 | HermiT | v0.71.1 detail |
|---:|---:|---|---:|---|
| 14572 | 37,696 | P1 | T | pre-model: false |
| 2738 | 116,620 | Cert | T | pre-model: false |
| 10140 | 173,658 | Cert | T | pre-model: false |

### Unsupported input (5, H = 4)

| ID | Ax | v0.70.0 | HermiT | v0.71.1 detail |
|---:|---:|---|---:|---|
| 9600 | 136 | Unsupported | 0.78 s | Unsupported pattern escape |
| 15993 | 222 | Unsupported | E | DLSafeRule, HermiT rejected a SWRL built-in |
| 9054 | 433 | Unsupported | 0.80 s | Top data property |
| 2526 | 551 | Unsupported | 0.99 s | DLSafeRule |
| 1270 | 101,733 | Unsupported | 5.17 s | Unknown custom datatype |

### Complete without reference (5, H = 0)

| ID | Ax | v0.70.0 | HermiT | v0.71.1 detail |
|---:|---:|---|---:|---|
| 786 | 14,685 | Unverified | T | 21.56 s |
| 1685 | 51,982 | Unverified | E | HermiT rejected an anyURI literal, 7.37 s |
| 2121 | 803,571 | Unverified | T | 28.13 s |
| 8737 | 2,544,794 | Unverified | T | 17.08 s |
| 16744 | 3,137,907 | Unverified | T | 24.13 s |

### Recovered from the old timeout set (1, H = 1)

| ID | Ax | v0.70.0 | HermiT | v0.71.1 detail |
|---:|---:|---|---:|---|
| 1508 | 16,707 | P1 | 33.97 s | 122.58 s |
