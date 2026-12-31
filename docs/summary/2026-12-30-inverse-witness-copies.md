# Can paired witness contexts repair inverse functionality?

Baseline v0.63.0 (56af485), Lean 4.36.0, one CPU worker, 16 GiB, no swap,
200 s. Feed the JSON from `ore.task` to `daliowl` with `DALI_ON=trace`.
Both 11629 and 9855 first failed the global at-most-one restriction on
specificallyServes, inverse to isSpecificallyServedBy. In the baseline
the restricted graphs had 3529 and 3532 nodes and phase 1 timed out.

Use 11629 as the gate. In EL saturation, scan each source's positive
existential requirements. When a filler's inverse functional edge has
multiple targets, redirect that demand to a fresh context seeded with
the filler. Rebuild the closure and repeat. Count normalized contexts
before removing bottom labels. With one copy per source node, role and
filler, the count rose from 13103 to 23471 to 34472 and reached the
threefold cap of 39309 while another copy was needed. Stop there.

In the second run index the copies by the pair of filler and original
predecessor contexts. A copy used as a predecessor inherits its original
context identifier. Keep the same cap and the six saturation passes
of the functional proposal. Context counts were 13103, 23461, 23774,
23859, 23892 and 23903. The 22472 redirections used 10800 copies.
The last pass submitted the graph to the checker. It failed the same
functional restriction. The split was still changing before that pass,
so this does not establish failure at a fixed point.

Stop at the failed gate. No candidate run on 9855 or release followed.
The next experiment isolates universal restrictions on 12012. See the
[rejected approach](../note/rejected/2026-12-30-inverse-witness-copies.md).
