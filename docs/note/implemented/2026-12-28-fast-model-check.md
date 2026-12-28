# Checking large EL models in seconds

Status: implemented

Version: v0.58.1

## Problem

A stage probe on the 39 EL timeouts left after v0.58.0 (ORE 2015 full track, 180 s) showed three
groups: about 15 ontologies built their EL model in seconds and spent one to two minutes checking it;
about 13 had model and certificate ready and spent the time in the rest of the classification over
up to a million names; 7 did not finish the saturation. This change is about the first group.

Two costs, found with stack samples (gdb attached to the running reasoner):

- `candNodes` and `holdsRow` find the node of a nominal with `Graph.nomOf`, a list lookup: with
  66,000 assertions and as many individuals, that is billions of string comparisons.
- `exRow` reads the forward edges of a node and then its backward edges. In a canonical model some
  nodes are the filler of very many existentials and have hundreds of thousands of backward edges,
  all with inverse roles. Every ∃r.∃s.C that fails at such a filler scans the whole list.

## Change

- `checkLocal` checks the assertions {a} ⊑ C with `assertsRef`, which looks nominals up in a hash map
  (`assertsRef_eq_assertsFast`, v0.47) and is proved equal to the plain check (`assertsRef_eq`).
- `bwdRoles`: the roles on the backward edges of each node, each once. `exRowB` reads the backward
  list only when the role is among them; `exRowB_eq` and `holdsRowB_eq` prove that this gives the
  same answer as `exRow` and `holdsRow`, and `inclLocal` uses `holdsRowB`.

## Results

| ontology (EL, full track) | v0.58.0 | v0.58.1 |
|---|---:|---:|
| ore_ont_14216 | 148 s | 51 s |
| ore_ont_5602 | 153 s | 33 s |
| ore_ont_7993 | timeout | 49 s |
| ore_ont_5781 | 129 s | 48 s |

Same output where both finish. ORE 2015 up to 10,000 axioms beside v0.58.0 in the same run: EL 165
both, 3 % less time; DL 152 against 153, the difference ore_ont_16303 at the limit (292 s in v0.58.0,
timeout here; a DL ontology this change does not touch), DL time otherwise the same. Regression counts
unchanged. The 39 EL timeouts that v0.58.0 left at 180 s, one at a time beside the ELK results: 11 now
classify (ore_ont_14216, 5602, 5781, 7993, 7868, 2046, 2253, 5760, 9768, 795, 2828), none wrong,
so 24 of the 52 EL timeouts of the full track classify (13 with v0.58.0). The other 28 stay at the
limit: classification after the certificate over very many names, saturation, and models the
checker refuses (see the probe groups above).
