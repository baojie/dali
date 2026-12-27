# Summary: group satisfiability tests, chosen by measured cost (v0.48.0)

## Question and baseline

After v0.47.0, ore_ont_960 (a SWEET module) took 1,214 s alone, almost all of it in 2,078
satisfiability tests of single names, each from a pre-model of hundreds of nodes. Can one search settle
many names at once without new proofs, and without slowing the ontologies whose tests are cheap?
Baseline: v0.47.0, ORE up to 10,000 axioms EL 158, DL 130. Measurements on a 128-core, 1 TB server
shared with other users (load around 35 during the ORE runs); v0.47.0 and v0.48.0 always run at the same
time, so they see the same load. Limits: 300 s per ontology, 3 in parallel each.

## How to reproduce

```
python3 -B scripts/ore.py run --track el/classification --reference elk --max-axioms 10000 --jobs 3 --timeout 300 --tag=-v48
python3 -B scripts/ore.py run --track dl/classification --reference hermit --max-axioms 10000 --jobs 3 --timeout 300 --tag=-v48
.lake/build/bin/daliowl < t960.json      # task file as in the v0.47.0 summary; the stats line counts groups
```

## Results

- Groups of 32 from the pre-model only: ORE EL 158 (661 s to 616 s); DL nine SWEET modules newly
  classified, but ore_ont_10702 37 s to 145 s and 394 4.5 s to 10.5 s, with the same output.
- Groups of 32 also without a pre-model: 10742 153 s to 20 s, 6566 108 s to 25 s, but 13578 6 s to
  279 s and 3349, 8641 timed out. 81 % of 13578 was in the role-chain code (`Graph.ends` over all edges
  for each of about 334 nodes per group graph); with chains over the adjacency rows 51 s.
- Group size on two ontologies (seconds):

  | k | 1 | 4 | 8 | 16 | 32 |
  |---|---|---|---|---|---|
  | ore_ont_13578 | 5.5 | 14 | 20 | 31 | 52 |
  | ore_ont_10742 | 163 | 48 | 30 | 23 | 20 |

  The two have similar group graphs; a single test costs 6 ms in 13578 and 180 ms in 10742.
- Adaptive variants (k from 8, wait 2; from 2, wait 4; from 2 with a cap after a failure), alone, output
  identical to v0.47.0: the first gave 394 6.1 s, 10702 53 s, 13578 6.7 s, 10742 21 s, 960 187 s (78
  groups, 10 single tests); the others lost on 13578 (17.6 s) or on 10742 (138 s, an early failure kept
  the groups at 2). A trace of the first on 394 shows groups growing to 32 and one group of 32 taking
  9.2 s; on 10742 every group pays.
- ORE side by side with v0.47.0: EL 158 and 158; DL 130 and 138 (new: 960, 148, 1790, 6765, 7474,
  8322, 8999, 9668, 14194; lost 16303, 275 s with v0.47.0). No different answer. Both classify: EL 701 s
  to 567 s, DL 1,117 s to 1,003 s. Faster: 10742 159 s to 22 s, 13113 147 s to 3 s, 13035 59 s to 4 s,
  2744 42 s to 3 s. Slower: 3349 151 s to 287 s, 541 70 s to 118 s, 10702 37 s to 62 s, 14123 30 s to
  53 s, 8641 43 s to 66 s.
- Full build with the kernel proofs; `#print axioms` of the nine theorems as in v0.47.0: only propext,
  Classical.choice, Quot.sound. Random-test counts as before; unit tests pass; KRSS 5, DIG 45, Liebig 31,
  WebOnt 182 with 0 wrong, modularity 6, misc 6, OWL 2 RDF/XML Approved 350/350, Extracredit 22.

## What they show

Testing many names in one search pays exactly where a single test has a large fixed cost (a big
pre-model, a big TBox), and loses where tests are cheap, because the search on one graph with k roots is
superlinear in k. No structural count told the two cases apart, while the measured cost of a test did.
The remaining slowdowns come from groups that fail: one unsatisfiable name or one hard branch makes the
search backtrack over all the other roots before the group is split.

## Next

- Fail fast in groups: give a group search a budget of a few single-test times, and leave out names
  whose single tests were expensive or that told subsumptions place under another untested name.
- Look at 3349 and 16303 with the decision trace.
- Roadmap 3.6 step 2 (time by phase on the large ontologies), once the v0.47.0 full tracks are compared.
