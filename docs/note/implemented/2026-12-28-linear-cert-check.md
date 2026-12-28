# Checking EL certificates in linear time

Status: implemented

Version: v0.58.2

## Problem

After v0.58.1, 28 of the 52 EL timeouts of the ORE 2015 full track were still at the 180 s limit.
In the stage probe, about 13 of them had built their EL model and their certificate in under a
minute, and the run then stopped somewhere in the rest of the classification over up to a million
names. Stack samples of ore_ont_13355 (396,047 axioms) every 15 s from 30 s to 150 s all showed the
same frames: `ELCert.check`, then `ELCert.concl`, then `List.get?`.

`concl` found the axiom of a step `.ax k` as `(EL.inclusions K)[k]?`. `EL.inclusions K` is a list,
so the index costs k steps, and it is rebuilt in every call. A certificate cites each axiom about
once, so the check was quadratic in the number of axioms: for 13355 it took more than two minutes,
while the builder that wrote the certificate took ten seconds.

## Change

`ELCert.check` builds `(EL.inclusions K).toArray` once and passes it to `concl`, which reads the
axiom by array index. `concl_sound` and `good_foldl` take the array with a proof that its entries
are in `EL.inclusions K`; `check_sound` gives that proof from `List.getElem?_toArray`. Nothing else
changes: the certificate format, the builder, and the facts the checker accepts are the same.

## Results

ORE 2015 up to 10,000 axioms beside v0.58.1 in the same run: DL 152 both, time 0.99; EL 165 both,
4 % less time. Regression counts unchanged; `#print axioms` unchanged.

The 28 EL timeouts left by v0.58.1, one at a time at 180 s beside the ELK results: 13 now
classify: twelve in that run (ore_ont_9498, 13224, 1559, 16008, 3836, 14459, 13355, 8486, 9674, 868,
11739, 12387), none wrong, in 29 to 131 s, and one more below; ore_ont_13355 goes from a timeout to 29 s. ore_ont_10689 (981,144 axioms) was
counted out of memory in that run, but the memory was the test script's: it reads the 1.46 GB answer
and the reference of the same size into Python sets. Dali alone peaks at 6 GB, finishes in 139 s and
gives the 14,809,043 subsumptions of ELK exactly (compared by sorting on disk). So 37 of the 52 EL
timeouts of the full track classify (24 with v0.58.1); 15 stay at the limit.

The other 15 are in the other groups of the probe: saturation not done in 180 s, and models the checker
refuses or does not finish.
