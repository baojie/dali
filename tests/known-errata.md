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
