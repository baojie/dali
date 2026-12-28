# Summary: DL above 10,000 axioms, first cycle of profile, reflect, search, change (v0.58.2 to v0.59.0)

## Question and baseline

The full DL track of ORE 2015 with v0.52.0 leaves 119 ontologies above 10,000 axioms with a reference
and no answer. Where does each stop, and what would move the largest groups? Runs on a 128-core shared
server, 200 s per ontology, 8 at a time (the comparison: two builds at the same time).

## How to reproduce

`DALI_ON=trace` makes `daliowl` print one line on stderr at each phase boundary, every 64 names and 128
rows, and for slow tests; the runner stamps the lines with the wall clock. Feature counts and
individual types come from the JSON of the front end; `perf record -g` for single phases.

## Profile: where the 119 stopped with v0.58.1 plus the duplicate removal

| Stops in | n | Typical |
|---|---:|---|
| satisfiability tests | 48 | 7,600 names |
| pre-model search | 28 | 60,000 individuals; data ranges in 21 TBoxes |
| EL certificate | 14 | 220,000 inclusions, no ABox |
| consistency | 12 | 100,000 individuals |
| solved within 200 s | 17 | partly by v0.53 to v0.58 |

## Reflection

Three profiles, three surprises: the first large ontology spent its time removing duplicates, not
reasoning; "data ranges in the TBox" meant only the separation of objects from data; and large ABoxes
have very few individual types (750,000 individuals, 4 types). Search time on the types went into
subset blocking over lists.

## Literature

ABox abstraction and summarization (Glimm and others, ISWC 2014; Dolby and others, SHER), Konclude's
coupling of saturation and tableau (Steigmiller, Glimm, Liebig 2014), parallel ABox reasoning with
caches (Steigmiller and Glimm, DL 2020). Found by web search; read as abstracts and snippets only.

## Changes and results

Quadratic duplicate removal (`note/implemented/2026-12-28-quadratic-preparation.md`), ABox abstraction
and the split with data ranges (`2026-12-28-abox-abstraction.md`), label signatures for blocking
(`2026-12-28-label-signatures-for-blocking.md`). Against v0.58.2, at the same time on the same server:

| | v0.58.2 | v0.59.0 |
|---|---:|---:|
| 119 large DL timeouts, classified within 200 s | 11 | 17 |
| time over the 11 both classify | 774 s | 46 s |
| DL up to 10,000 axioms, passed or no reference, 180 s | 105 | 106 |

No ontology lost; the six new answers equal HermiT's (ore_ont_1685 after removing the URI data
assertions HermiT cannot read). Of the six, five come from the duplicate removal and one from the
abstraction. Suites, random-test counts and axioms unchanged.

With v0.59.0 the 119 stop in: satisfiability tests 56, pre-model search 23, search on the types 15,
certificate 5, consistency 3, unsupported 1; solved 17.

## What it does and does not show

The comparison runs were made before a last edit that builds the signature array through a list (the
kernel does not reduce `Array.map`, which broke four example proofs); suites and random tests ran after it.
The counts are one run at 200 s on a loaded server, not the 180 s protocol; the full track was not
rerun. The abstraction moves ontologies to a later phase more often than it solves them. The
separate effect of the data split and of the signatures on the counts was not measured.

## Next

The satisfiability phase (56): measure cost per test and graph size, then individual reuse or caching.
Search on the types (15): concept ids. Unfolded models: check through the map to the small model.
