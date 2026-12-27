# Summary: phases of the DL timeouts up to 10,000 axioms, and the pre-model search (v0.48.0 to v0.50.0)

## Question and baseline

Of the ORE 2015 DL classification ontologies up to 10,000 axioms with a HermiT reference, 56 time out
at 180 s with v0.47.0. Where does their time go, and what would shorten the largest group? Runs on a
128-core server shared with other jobs.

## How to reproduce

- The 59 names (56 timeouts, 3 unsupported) rerun with v0.48.0 at 180 s: `ore.py`'s task builder and
  `daliowl`, 4 at a time.
- The remaining timeouts at up to 900 s with a build that prints a line at the phase boundaries
  (classification start, pre-model, every 64 names in the satisfiability phase, every 128 rows in the
  subsumption phase), each stderr line stamped with the wall clock by the runner; 8 at a time.
- ore_ont_960 alone: `perf record --call-graph dwarf` for the first 30 s; builds that count steps,
  branches and clashes; a build that times only the pre-model (`timed` around `K.premodel`).

## Results

- v0.48.0 at 180 s classifies 3 of the 56 (13545, 12955, 5964).
- The other 53 by phase: 33 SWEET modules (pre-model 40–250 s, satisfiability phase 100–150 s,
  subsumption phase about 50 s; 183–560 s in all); 8 whose first satisfiability test does not end in
  900 s (35 to 318 names); 8 with expensive tests in the satisfiability phase; 4 with thousands of
  subsumption tests. Reading and preparation take under a second.
- ore_ont_960, pre-model: about 50,000 steps in 45 s, 79 clashes, 2,600 branches, 206 nominal merges;
  0.2 ms per step at first, 1.2 ms at 11,000 facts, with 1,156 nodes throughout. Profile: 80 % in the
  rule finder.
- Four changes to the finder: pre-model 43.2 s (one) and 48.8 s (all four) against 44.7 s; outputs
  byte-equal. Rejected (`note/rejected/2026-12-27-finder-memoization.md`).

## What they show

The SWEET modules are the largest group and the closest to the limit; their cost is per search step
and grows with the number of facts, not with the number of branches or the size of the labels. The
profile's attribution to single rules did not predict the effect of memoizing them, and comparisons of
total run times hid changes to a 45 s phase on a shared server.

## Next

- Stall accounting by rule and by phase (roadmap L0): steps, rule applications, nodes visited per rule,
  facts scanned per step, with a timer per phase.
- Then the representation of the search state (L1), if L0 confirms work over all facts per step.
