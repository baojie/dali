# EL certificates and the EL model with nominals (v0.57.0, v0.58.0)

Roadmap §3.6 L7: after the count of non-Horn axioms (`2026-12-27-horn-count.md`), the EL side.

## What was done

- v0.57.0: certificates for EL subsumptions (`Dali/ELCert.lean`, proved checker; `Dali/ELBuild.lean`,
  unproved saturation on concepts). The classifier takes unsatisfiable names and subsumptions from
  the checked certificate before any tableau test.
- v0.58.0: the EL model takes nominals and disjointness; consistency of a knowledge base with
  assertions from its checked EL model; `checkLocal` checks an assertion only at the node of its
  individual.

## Results

| | v0.56.0 | v0.57.0 | v0.58.0 |
|---|---:|---:|---:|
| ORE EL up to 10,000 axioms (300 s) | 164 | 165 | 165 |
| ORE DL up to 10,000 axioms (300 s) | 151 | 152 | 152 |
| EL time on the common passes, against the previous release | | −9.6 % | −10 % |
| 52 EL timeouts of the full track (180 s) | 0 | 7 | 13 |

No wrong answer anywhere; regression counts unchanged in both releases.

## What went wrong on the way

- The first version of v0.58 checked each assertion at every node: 8744 took 57 s instead of 0.5 s.
  Seen only in the paired ORE run, not in the targeted tests, which were on ontologies with few
  individuals.
- Skipping the pre-model search when the EL model is accepted looked free on the targeted
  ontologies and doubled ore_ont_1481; it was dropped.
- Three large EL ontologies at a time did not fit in 18 GB; the run was finished one at a time. The
  memory was mostly the test script's (above), not Dali's.

## The 39 timeouts measured (v0.58.1)

A stage probe of the 39 EL timeouts at 180 s put them in four groups: the model check slow (about
15, knowledge bases with many assertions), classification after the certificate over up to a million
names (about 13), saturation not done (7), and models the checker refuses or does not finish. Stack
samples showed two costs in the model check: assertions checked through the generic inclusion path,
and the backward rows scanned for every ∃. v0.58.1 removes both: 11 of the 39 now classify, 24 of the
52 EL timeouts in all, none wrong. See `docs/note/implemented/2026-12-28-fast-model-check.md`.

## The certificate check (v0.58.2)

Of the 28 left, the group stopped after the certificate spent its time in the certificate check, not
in the classification: stack samples of ore_ont_13355 showed `ELCert.concl` indexing the list of
axioms at every step. With the list made an array once, 13 of the 28 classify: 37 of the 52 in all,
none wrong. ore_ont_10689 was first counted out of memory; sampled RSS showed Dali at 6 GB at most,
and the memory was the test script's, which holds the answer and the reference (1.46 GB each) in
Python sets. Compared by sorting on disk, its 14.8 million subsumptions are those of ELK. See
`docs/note/implemented/2026-12-28-linear-cert-check.md`.

The probe's reading "slow after the certificate" was wrong by one stage: its stage line printed the
size of the built certificate, and the check came after it without a line of its own. A stage
line per function called, not per value printed, would have shown it at once.

## Copies in the saturation (v0.59.1)

Of the last 15, seven had not finished the EL saturation, all with 10^5 assertions or more. Stack
samples of ore_ont_13482 showed first a quadratic duplicate removal of the individuals (removed in
v0.59.0 by the DL work, which found the same step), then `EL.State.edge` copying the set of
successors of a role on every edge, because the set was read out of the map while the map still held
it. Taking it out first: 12 of the 15 classify (5 with v0.59.0 alone), 49 of the 52 in all, none
wrong. See `docs/note/implemented/2026-12-28-el-saturation-copies.md`.

The last three fixes of the day were the same kind of mistake: a step linear in its input that became
quadratic through a list index, a duplicate removal by comparison, or a shared value that Lean
copies before changing it. None shows on ontologies up to 10,000 axioms, which is why ORE's small
track did not find them. Stack samples found each in a few minutes.

## Nominal merging (v0.60.0)

ore_ont_1579 has 66,423 `SameIndividual` axioms; the EL model gave each individual its own node, so
the checker always refused it. With the nominal rule of EL++ (S(x) = S(m) when {m} is a subsumer of
x, one node for both) the model is accepted; checking it then spent 100 s finding nodes of nominals in
a list, now a hash map. 51 of the 52 EL timeouts classify, none wrong, none lost; on ORE up to 10,000
axioms one more DL and one more EL ontology, and EL time halved. See
`docs/note/implemented/2026-12-28-el-nominal-merging.md`.

## Next

The last EL timeout (ore_ont_3524, 1.97 million axioms); hybrid classification for Horn DL ontologies (roadmap L7 step 5).
