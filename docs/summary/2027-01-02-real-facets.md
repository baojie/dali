# Partition irrational witnesses at rational endpoints

The v0.74.0 reader rejected the quoted tilde in ORE 9600. With the
new reader, one worker with trace enabled in a 12 GiB scope without
swap, 180 s limit, classified the ore.task JSON in 0.04 s. All 252
distinct nonempty rows match HermiT. No unknowns.

The numeric tests exercise equal, reversed and strict bounds, inclusion
and separation across documents, and three distinct irrational witnesses.
All 80 Python tests passed. The Lean build, random counts and axiom audit
matched the preceding release.
