# Nominal merging in the EL model

Status: implemented

Version: v0.60.0

## Problem

After v0.59.1, three of the 52 EL timeouts of the ORE 2015 full track were left. With
`DALI_ON=trace`, ore_ont_1579 built its EL model in seconds, the checker refused it, and the
consistency test went on to the tableau. The ontology has 66,423 `SameIndividual` axioms, read as
{a} ⊑ {b}. The EL model of v0.58.0 gave every nominal a node of its own, so an axiom {a} ⊑ {b} with
a ≠ b could not hold in it: the model was always refused when two individuals were the same.

## Change

- `EL.saturate` gets the nominal rule of EL++ in the simple form: when a nominal name m is a subsumer
  of x (x ≠ m), S(x) and S(m) are made equal, now and for every later subsumer of either
  (`State.nomIn`, `State.mem`). `EL.model?` then gives x the node of the least nominal name among its
  subsumers, so all names that stand for one individual share a node. The rule assumes x is not
  empty; when x is empty the model is wrong and the checker refuses it, as before. No chain of roles
  through a merged node is completed: such a model is refused too.
- With the model accepted, checking it was slow: `gciAtRow` evaluated {a} ⊑ {b} through `holdsRow`,
  which finds the node of b by `Graph.nomOf`, a search in the list of 130,000 nominals. `holdsAtL`
  and `gciAtRow` now compare the two nodes looked up in the hash map (`holdsAtL_eq` covers the new
  case; `assertsRef_eq_assertsFast` is unchanged).

## Results

ore_ont_1579: timeout to 56 s alone, 67 s in the comparison script (the consistency stage, mostly the model check, from 158 s to
54 s with the second change). The 52 EL timeouts of the full track, one at a time at 180 s beside
the ELK results: 51 classify, none wrong (49 with v0.59.1). The 49 that classified before all still
do, so the rule loses none. ore_ont_10749 passes at 166 s, close to the limit: its time is one hard
satisfiability test outside the EL model (120 s with or without the pre-model). ore_ont_3524 is left.

ORE 2015 up to 10,000 axioms beside v0.59.2 in the same run: DL 153 against 152 (ore_ont_15615 in
220 s, a timeout before), time 0.97; EL 165 against 164 (ore_ont_10749), time over the others 0.50.
Regression counts unchanged; `#print axioms` unchanged.

Tried and dropped: building the pre-model only at its first use (a `Thunk`), and skipping it for a
test the EL model expects unsatisfiable. On 10749 the one hard test took as long either way.
