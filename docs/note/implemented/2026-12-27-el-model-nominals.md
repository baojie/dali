# The EL model with nominals and disjointness

Status: implemented

Version: v0.58.0

## Problem

After v0.57.0 most of the EL timeouts of the ORE 2015 full track were not slow in the subsumption
tests: they never reached them. The canonical model of `Dali/EL.lean` (v0.49) applied only to EL
without nominals and without C ⊑ ¬D, so for OWL 2 EL ontologies with nominals or disjointness the
first phase fell back to the pre-model search of v0.38, and ontologies with an ABox proved their
consistency with a tableau run over all individuals.

## Change

- `EL.isEL` accepts nominals and `EL.applies` accepts right sides ¬D with D in EL. In the
  saturation each nominal {a} is a name of its own, so it gets a context and a node; C ⊑ ¬D is
  saturated as C ⊓ D ⊑ ⊥. The model maps each nominal to the node of its name and is refused when
  that name is unsatisfiable. Nothing here is proved: when a nominal is derived at a second node
  (the case where EL with nominals needs merging), the model fails the check and the reasoner falls
  back as before.
- `classify`: when the knowledge base has assertions and the split of v0.28 applies, a checked EL
  model of the whole knowledge base is the witness of its consistency, instead of a tableau run.
- `classifyCore` builds the EL model once. A first version also skipped the pre-model search when
  the EL model was accepted; that made ore_ont_1481 twice as slow (11.5 to 24.8 s), because the few
  group tests left had started from the pre-model. The pre-model is kept.
- `Graph.checkLocal`: a nominal holds only at its own node, so `candNodes` returns that node for
  {a} (`mem_candNodes` extended). Without this every assertion {a} ⊑ C was evaluated at every node,
  and with thousands of individuals the check cost a minute (ore_ont_8744: 0.5 s with v0.57.0, 57 s
  with the first version of this change, 0.13 s with the fix).

## Results

- ORE 2015 up to 10,000 axioms, 300 s, beside v0.57.0 in the same run: the same answers and pass
  counts (DL 152, EL 165); EL 10 % less time (ore_ont_6566 41 s to 0.2 s, ore_ont_8641 10 s to
  0.5 s, ore_ont_1481 11.5 to 6.3 s), DL the same (+0.3 %). Regression counts unchanged.
- The 52 EL timeouts of the full track (v0.52.0), 180 s: 13 classify (7 with v0.57.0), none wrong
  against the ELK references. New: ore_ont_11502 (3 s), 6076 (5 s), 6102 (8 s), 9792 (3 s), 4557
  (144 s), 16619 (5 s). Run with one ontology at a time under 16 GB: three at a time under a common
  18 GB cap were killed for memory twice, so the model and the pre-model together are larger than
  either alone on these ontologies; this is still to be measured.
