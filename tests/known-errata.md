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
