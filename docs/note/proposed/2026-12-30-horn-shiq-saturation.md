# Consequence-based saturation for Horn-SHIQ

status: proposed
date: 2026-12-30
context: roadmap §3.6 L7, item A7 (`docs/2026-12-24-roadmap.md`). After v0.62.0 (hybrid classification,
`docs/note/implemented/2026-12-29-hybrid-horn-classification.md`), 27 of the 59 all-Horn DL timeouts of
the count classify, and 1 of the 14 nearly Horn ones. On the rest, for example ore_ont_11623 and
ore_ont_1016, the checked partial model is accepted but the tableau tests left over do not end.
This note is the brief for whoever takes A7.

The [first step](../implemented/2026-12-30-functional-witnesses.md) covers the model
side of global functionality in v0.63.0. The [universal rule](../implemented/2026-12-30-universal-witnesses.md)
and a model proposal for named universal fillers followed in v0.64.0.
[Paired witness copies](../rejected/2026-12-30-inverse-witness-copies.md)
failed on inverse functionality. Other rules and completeness remain open.

## Idea

The EL certificate (`Dali/ELBuild.lean` writes it, `Dali/ELCert.lean` checks it, `ELCert.check_sound`)
derives subsumptions with the rules of ELK: `refl`, `top`, `ax`, `trans`, `andI`, `andL`, `andR`,
`exMono`, `exRole`, `exChain`, `exTrans`, `exBot`, `botE`, `clash`. A Horn-SHIQ ontology also has
inverse roles, ∀ on the right, and ≤1 (functional) restrictions. The consequence-based calculus for
Horn-SHIQ (Kazakov, IJCAI 2009; Kazakov, Krötzsch and Simančík on ConDOR and the ELK line) adds rules
for these, for example:

- C ⊑ ∃r.D and C ⊑ ∀r.E give C ⊑ ∃r.(D ⊓ E);
- C ⊑ ∃r.D and D ⊑ ∀r⁻.E give C ⊑ E;
- C ⊑ ∃r.D, C ⊑ ∃r.E and C ⊑ ≤1 r.⊤ give C ⊑ ∃r.(D ⊓ E) (and the inverse form);
- inverse role inclusions and transitivity through ∀ (the ∀⁺ rule).

The aim is a saturation that proves every subsumption between names of a Horn-SHIQ TBox, so that the
tableau runs for no name of a Horn ontology. Non-subsumptions still need a checked model: the
saturation's contexts give one (the A6 partial model, built from the same derived facts), checked by
`Graph.checkLocal`.

## What to do

1. **Measure first.** On the Horn DL timeouts left by v0.62.0 (the 59 + 14 listed in the A6 brief, and
   the 198 of the A6 run), count which Horn constructors the remaining time depends on (inverses, ∀,
   ≤1), using `scripts/ore-horn.py` and `DALI_ON=trace`. Report the count before writing the calculus.
2. **Extend the certificate.** New `ELStep` cases for the rules that the count asks for, each with its
   case in `ELCert.concl` and in the proof of `ELCert.check_sound`. The writer in `ELBuild` stays
   unproved. The check must stay linear (an array of facts, no list lookups; see v0.58.2).
3. **The model side.** Make the A6 model builder use the new facts so that its proposals satisfy the
   ∀ and ≤1 axioms (merging the successors that a functional role forces), and keep the
   fallback to the tableau when the check refuses a model.
4. **Classification.** For a Horn KB whose certificate and model both pass, take all subsumptions from
   the certificate and all non-subsumptions from the model; no tableau test.

## Done when

- A measured gain on the Horn DL timeouts at 200 s beside v0.62.0, on one machine with the same
  concurrency, one process per ontology at 12 to 16 GB; new answers equal HermiT's, compared on disk
  with `sort -u` and `comm` (a reference HermiT cannot produce is reported as unchecked, not as equal).
- ORE 2015 up to 10,000 axioms beside v0.62.0: no loss, no wrong answer; borderline cases rerun alone.
- Regression baselines unchanged (`lake build dalitest`, then `.lake/build/bin/dalitest`: 2691/309/0,
  2698/302/0, 2793/200/7, 2518/464/18; SHOQ 2610/390, disagree 0; dig 45/0/3/1; unit tests 76;
  `#print axioms` on the main theorems shows only `propext`, `Classical.choice`, `Quot.sound`, with
  `ELCert.check_sound` among them).
- A new feature: minor version (v0.63.0; check `git tag` first), with `lakefile.toml`, the three READMEs
  (status line, paragraph, version table), CHANGELOG, `docs/design.md`, the course (en and zh, lecture 13
  on saturation and its slides together), a note in `docs/note/implemented/` and a summary in
  `docs/summary/`.
- It may be done in steps (one constructor per release, each a patch or minor version by the rules);
  if step 1 shows that the time is not in Horn reasoning, a summary saying so is the result.

## Rules that apply

Lean core only (no Mathlib, `sorry`, `native_decide`); the search may be unproved, the checker stays
proved; English; no personal information or machine names in the repository. Keep the group-size
probing of v0.61.0 in phase 1 of `classifyCore`. See `CLAUDE.md`.
