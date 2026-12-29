# Hybrid classification for Horn and nearly Horn DL ontologies

status: proposed
date: 2026-12-29
context: roadmap §3.6 L7, item A6 (`docs/2026-12-24-roadmap.md`). Of the 157 DL timeouts of the full track
with v0.52.0, 59 are all Horn and 14 have 1 to 10 non-Horn inclusions (`docs/summary/2026-12-27-horn-count.md`).
All 52 EL timeouts classify since v0.61.1, through the checked EL certificate and the checked EL model.
This note is the brief for whoever takes A6. A7 (Horn-SHIQ consequence-based saturation) is a separate
item and not part of it.

## Idea

Classification has two kinds of answers:

- **A ⊑ B holds**: needs a proof. `ELBuild.build` (unproved) writes a derivation of every EL subsumption
  it finds and `ELCert.check` (proved, `ELCert.check_sound`) accepts it. The certificate is sound for any
  K, since its steps only use inclusions of K. How `ELBuild.build` treats non-EL inclusions (skips them,
  or gives up) has not been checked; step 1 finds out.
- **A ⋢ B**: needs a finite model of K with an A element outside B, checked by `Graph.checkLocal`.
  For EL KBs, `EL.model?` gives one model that refutes every non-subsumption at once.

For a DL ontology, call a name A *EL-closed* when every inclusion that can fire from A (the closure of the
left sides reachable from A through subsumers and ∃ fillers) is in the EL fragment of `EL.applies`.
For such A the EL saturation is complete: its subsumers of A are all of them. Hybrid classification
takes those names from the certificate (subsumptions) and from one checked model (non-subsumptions), and
runs tableau tests only for the names that reach a non-EL inclusion.

## What to do

1. **Measure first.** On the Horn and nearly Horn DL timeouts (list them with `scripts/ore-horn.py` over
   the DL classification track and the timeouts of a v0.61.1 run of `scripts/ore.py run --track
   dl/classification`), trace with `DALI_ON=trace` how many facts the `certificate:` line reports today
   and in which phase the time goes. The certificate may already cover most subsumptions; then the
   remaining cost is the non-subsumption side.
2. **The model for the non-subsumptions.** The canonical EL model of the EL-closed part is not a model
   of K by itself. Options, cheapest first:
   - extend it: give the nodes of EL-closed names the labels the saturation gives and check the whole
     graph with `Graph.checkLocal`; where a non-EL axiom fails at a node, drop that name from the
     hybrid set and let the tableau handle it;
   - or join it with the model the tableau already finds for the other names (`CModel`s are checked
     one by one; a union of disjoint checked models is a model when no nominal is shared).
   Whatever is chosen, every "satisfiable" or "not subsumed" answer must come from a checked model.
3. **Skip the tableau** for EL-closed names: phase 1 and phase 2 of `classifyCore`
   (`Dali/Classify.lean`) already take hits from models and facts from `certSub`; the gain is in not
   generating the candidates of those names at all.
   Keep the group-size probing of v0.61.0 in phase 1 (the variables `home`, `trial` and `period`).

## Done when

- A measured gain on the Horn and nearly Horn DL timeouts at 200 s (count that classify, and time over
  those both versions solve), run side by side with v0.61.1 on one machine, one big ontology at a time
  at 16 GB; the new answers equal HermiT's (compare on disk with `sort -u` and `comm`, as in
  `docs/note/implemented/2026-12-29-el-last-timeouts.md`).
- ORE 2015 up to 10,000 axioms beside v0.61.1: no loss, no wrong answer; borderline cases rerun alone.
- Regression baselines unchanged (`lake build dalitest`, then `.lake/build/bin/dalitest`: 2691/309/0,
  2698/302/0, 2793/200/7, 2518/464/18; SHOQ 2610/390, disagree 0; dig 45/0/3/1; unit tests 76;
  `#print axioms` on the 9 main theorems shows only `propext`, `Classical.choice`, `Quot.sound`).
- A new feature: minor version (v0.62.0; check `git tag` first), with `lakefile.toml`, the three READMEs
  (status line, paragraph, version table), CHANGELOG, `docs/design.md`, the course (en and zh, lecture
  and slides together), a note in `docs/note/implemented/` and a summary in `docs/summary/`.
- If the measurement of step 1 shows no room, a summary saying so (and a note in `rejected/`) is the result.

## The ontologies of the count

The DL timeouts of the full classification track with v0.52.0 at 180 s, as counted by `scripts/ore-horn.py`
(`docs/summary/2026-12-27-horn-count.md`).

All Horn (59):

```
ore_ont_10068 ore_ont_10125 ore_ont_10127 ore_ont_11110 ore_ont_11629 ore_ont_12012
ore_ont_12203 ore_ont_12208 ore_ont_12448 ore_ont_12528 ore_ont_12901 ore_ont_13581
ore_ont_13949 ore_ont_14221 ore_ont_14375 ore_ont_14556 ore_ont_14572 ore_ont_14742
ore_ont_14861 ore_ont_14881 ore_ont_15418 ore_ont_15536 ore_ont_15733 ore_ont_15991
ore_ont_16586 ore_ont_16596 ore_ont_16669 ore_ont_16701 ore_ont_16744 ore_ont_191
ore_ont_2121 ore_ont_2302 ore_ont_2454 ore_ont_2578 ore_ont_2622 ore_ont_318
ore_ont_3274 ore_ont_330 ore_ont_3575 ore_ont_3658 ore_ont_3873 ore_ont_3914
ore_ont_4187 ore_ont_4510 ore_ont_4737 ore_ont_4755 ore_ont_5059 ore_ont_5481
ore_ont_5566 ore_ont_6298 ore_ont_6478 ore_ont_6896 ore_ont_6910 ore_ont_7581
ore_ont_786 ore_ont_8737 ore_ont_8933 ore_ont_9567 ore_ont_9855
```

With 1 to 10 non-Horn inclusions (14):

```
ore_ont_10929 ore_ont_1445 ore_ont_14684 ore_ont_14897 ore_ont_1508 ore_ont_15635
ore_ont_16542 ore_ont_16632 ore_ont_1685 ore_ont_2504 ore_ont_3816 ore_ont_6446
ore_ont_7584 ore_ont_9684
```

## Rules that apply

Lean core only (no Mathlib, `sorry`, `native_decide`); the search may be unproved, the checker stays
proved; English; no personal information or machine names in the repository. See `CLAUDE.md`.
