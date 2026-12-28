# Two quadratic steps before the EL model

Status: implemented

Version: v0.59.1

## Problem

After v0.58.2, 15 of the 52 EL timeouts of the ORE 2015 full track were still at the 180 s limit.
In the stage probe, 7 of them had not even finished the EL saturation; all have many assertions
(ore_ont_13482: 631,131 axioms, 293,195 of them assertions). Stack samples of 13482 every 25 s
showed two costs, one after the other.

1. For the whole first two minutes, `classify` was in `List.eraseDups` on strings. Its first line
   decides whether to search from a pre-model, `16 ≤ (K.nomsWith .top).length && !K.splitOKB`, and
   `nomsWith` removes duplicates from the list of individuals by comparing each with all before it.
   With 10^5 individuals that is 10^10 string comparisons, for a value that is only used when
   `splitOKB` is false.
2. With that out of the way, the samples were all in `EL.State.edge`, copying arrays inside
   `HashMap.insert`. `m.insert r ((m.getD r {}).insert y)` reads the set of r while the map still
   holds it, so the set is shared and the insert copies it. For a node with 10^5 edges of one role
   (the class of many individuals, or a filler they share) every edge copied a set of up to 10^5
   entries.

## Change

- The first was removed in v0.59.0 by another change: `KB.nomsWith` removes duplicates with a hash
  set, proved equal to the list version. A first version of this change tested `!K.splitOKB` first
  instead and was dropped when v0.59.0 came.
- `EL.addTo` takes the set out of the map (`erase`) before the insert, so it is updated in place.
  The EL model builder is unproved; the checker of the model is unchanged.

## Results

The 15 EL timeouts left by v0.58.2, one at a time at 180 s beside the ELK results:

| | v0.59.0 | v0.59.1 |
|---|---:|---:|
| classify, none wrong | 5 | 12 |
| ore_ont_13482 | timeout | 58 s |
| ore_ont_10750 | timeout | 44 s |
| ore_ont_1306 | 110 s | 25 s |
| ore_ont_3560 | 66 s | 20 s |

v0.59.0 alone classifies 9499, 9400, 1555, 1306 and 3560; this change adds 10750, 13482, 6233, 15280,
1012, 14042 and 11395. So 49 of the 52 EL timeouts of the full track classify. Left: ore_ont_1579,
3524 and 10749, whose models the checker refuses or does not finish.

ORE 2015 up to 10,000 axioms beside v0.59.0 in the same run: DL 152 both, time 0.98; EL 165 against
164 (ore_ont_10749 in 298 s, a timeout at 300 s in v0.59.0), time 1.03 over the others, within the
spread of paired runs. Regression counts unchanged; `#print axioms` unchanged.
