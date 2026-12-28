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
- Three large EL ontologies at a time do not fit in 18 GB with v0.58; the run was finished one at a
  time. Memory of the EL model plus the pre-model is not yet measured.

## Next

The other 39 EL timeouts: measure where they spend their time now (the model refused because a
nominal needs a merge, or the certificate, or phase 2); EL with nominal merging in the model
builder; hybrid classification for Horn DL ontologies (roadmap L7 step 5).
