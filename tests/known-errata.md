# Test-data errata

## DL'98: ckb-gcis, LICENSED-VEHICLE and VEHICLE

The expected `ckb-gcis.tree` treats LICENSED-VEHICLE and VEHICLE as different classes.
The TBox defines LICENSED-VEHICLE as VEHICLE intersected with at least one LICENSE
successor, and VEHICLE already requires at least one LICENSE successor. Thus:

- LICENSED-VEHICLE is a subclass of VEHICLE by conjunction elimination.
- Every VEHICLE has a LICENSE successor, so every VEHICLE is a LICENSED-VEHICLE.

They are equivalent. The certified classifier establishes both subsumptions through
`isSubI` and `run_sound`. Six hierarchy entries differ because of this one equivalence;
75 of 81 expected entries match. This was established in v0.7 and is retained as an
explicit data discrepancy, not silently counted as an exact hierarchy match. The
`ckb-roles` tree omits LICENSED-VEHICLE instead.

## DL'98: fss-gcis, ACTION, PRODUCTION and USE

The three singleton rows in the reference tree have identical parents and
children. The tree uses only ACTION in the parent and child lists of neighboring
classes. The TBox forces the three names to denote the same class.

1. ACTION is a conjunction that includes PREDICATE. Every PREDICATE has at
   least one RESULT successor. Thus every ACTION meets the additional condition
   in the definition of PRODUCTION. The reverse inclusion follows by projecting
   ACTION from the definition of PRODUCTION.
2. Every PREDICATE is also an FSS. Every FSS has at least one PURPOSE successor.
   Thus every ACTION meets the additional condition in the definition of USE.
   The reverse inclusion follows by projecting ACTION from the definition of USE.

The raw tree comparison gives 120/134. The differences are the three equivalent
name lists, the children of PREDICATE and ten parent lists. To reproduce, run
`.lake/build/bin/dalibench data/dl98/tbox -v fss-gcis` after fetching the data
and building the benchmark. The separate `ERRATUM` line requires positive
`isSubI` proofs in both directions for each pair with ACTION and a second
comparison of every row with all occurrences of the three names expanded to
their equivalence class. The original tree and raw result stay intact.

## WebOnt: miscellaneous/Manifest010

This OWL 1 test imports the wine and food ontologies and expects three conclusions
of the form "some x has the drink PageMillWineryCabernetSauvignon and the food
Halibut". The ontologies do not entail them under the direct semantics:

- hasDrink occurs only in restrictions on classes of courses.
- No individual is asserted to belong to one of these classes, and no other axiom
  requires an instance of them.
- So all courses can be missing, and then nothing has a drink.

The reasoner answers "false" with a checked countermodel. To confirm this without the
encoding of the conclusions, `scripts/stage3.py` adds the axiom "nothing has a
hasDrink successor" to the premises and requires a checked model. Only then the result
is reported as `erratum`, never as `pass`. The OWL 2 test cases contain the other
tests on these ontologies, 001, 002 and 011, but not this one.

## WebOnt: description-logic/Manifest909

This OWL 1 test (in the OWL 2 suite: WebOnt-description-logic-909, Extracredit) expects the
ontology to be inconsistent. It encodes "N·K = 2K, M·K = 3K, N·M·K ≠ 5K for some finite K" with
functional roles and the class `only-d`, the nominal {d} that is also the class of everything with at
most 10⁹ f-K-to-1 predecessors. Nothing in the ontology requires any element besides d to exist:

- d has no predecessors by any role, so it is in `only-d` and in none of the counting classes
  (`finite`, `cardinality-N`, `cardinality-N-times-M`), whose definitions all ask for predecessors
  or successors.
- With all roles empty, every axiom holds in the interpretation with the single element d.

The reasoner answers "consistent" with a checked model. As for Manifest010, `scripts/stage3.py`
and `scripts/stage5.py` confirm it by adding "nothing has an f-K-to-1 successor" to the premises
and requiring a checked model; only then the result is reported as `erratum`, never as `pass`.
