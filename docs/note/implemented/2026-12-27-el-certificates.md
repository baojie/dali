---
created: 2026-12-27 21:30 -0800
author: baojie
issue: -
context: roadmap 3.6 (L7), the 52 EL and 59 Horn DL timeouts of ORE 2015 (`docs/summary/2026-12-27-horn-count.md`)
---

# Note: checked certificates for EL subsumptions

Status: implemented

Version: v0.57.0

## Problem

`Dali/EL.lean` computes the ELK saturation S(A) for every name, but uses it only as a candidate model:
it refutes the subsumptions that do not hold. Every subsumption A ⊑ B that holds is then proved by its
own tableau test (A ⊓ ¬B unsatisfiable, with a refutation). On ontologies above 100,000 axioms there
are tens of thousands of these, and all 52 EL timeouts of ORE 2015 are of this kind.

## Proposal

1. The saturation records, for every derived fact (A ⊑ B, or A ⊑ ∃r.B), the rule and the premises
   it came from: the ELK rules for ⊓ (both ways), ∃ (forward and back through an inclusion of the
   KB), ⊥ propagation over ∃, role inclusions, chains of length two and transitive roles.
2. A certificate is the list of these facts in derivation order. `ELCert.check K cert` walks it and
   accepts a fact only if its premises came before and the rule instance matches an axiom of K.
3. Theorem `ELCert.check_sound`: if the check passes, every fact in the certificate holds in every
   model of K. The proof is by induction on the list, one lemma per rule; the rules of EL have short
   semantic proofs, no tableau theory.
4. Classification takes the subsumptions from a checked certificate and keeps tableau tests only for
   what the certificate does not decide (non-EL parts, unsupported constructs).

Search, as now, is unproved; only the certificate check carries the answers. Nothing changes for
non-EL knowledge bases until step 5:

5. Later, hybrid classification: names that do not reach a non-Horn axiom (by the dependency
   graph of the told axioms) get their subsumptions from the certificate; the others keep the tableau.

## What was built

- `Dali/ELCert.lean`: `ELStep` (refl, top, ax, trans, andI, andL, andR, exMono, exRole, exChain,
  exTrans, exBot, botE, clash), `ELCert.check` and `ELCert.check_sound` (axioms: propext,
  Classical.choice, Quot.sound). A certificate is checked in one pass; each step compares a few
  concepts.
- `Dali/ELBuild.lean`: the saturation that writes certificates, on concepts with the ELK
  restriction (⊓ and ∃ put together only when they occur on a left side). Unproved.
- `classifyCore` builds and checks a certificate for every ontology before phase 1; a checked
  C ⊑ ⊥ makes a name unsatisfiable, a checked A ⊑ B answers a subsumption, each with its proof from
  `check_sound`. The rest is unchanged. Step 5 (hybrid classification) is not done: outside EL the
  certificate is used where it reaches.

## Results

- ore_ont_6198 (11,300 EL axioms): 147,888 steps, written and checked in 3.7 s; 50,185 subsumptions
  between names, as many as the EL saturation of `Dali/EL.lean`. Classification 300 s (timeout) to 6 s.
- ORE 2015 up to 10,000 axioms, 300 s, beside v0.56.0: EL 164 to 165 (ore_ont_6198; all EL ontologies
  up to 10,000 axioms now pass), 9.6 % less time over the EL ontologies both classify; DL 151 to 152
  (ore_ont_7216 in 7 s, timeout before), 0.2 % more time. Every other result the same; the regression
  counts unchanged.
- The 52 EL timeouts of the full track (v0.52.0, 180 s), rerun at 180 s: 7 of 52 classify, none wrong
  against the ELK references: ore_ont_6722 (113,623 axioms, 50 s, every answer from the
  certificate), 1082 (50,943, 32 s), 7455 (61,551, 16 s), 935 (21,585, 9 s), 11081 (27,205, 15 s),
  2317 (18,324, 3 s), 6198 (11,302, 10 s). The other 45 still time out; 37 of the 52 use nominals,
  disjointness or other constructs outside the EL fragment of `Dali/EL.lean`. This run was made
  before the clash rule was added.
- The certificate costs time where it does not help: ore_ont_960 and ore_ont_5502 about 5 % slower in
  paired runs (2.3 million steps on ore_ont_960).

## Not yet

Nominals are treated as names (sound, not complete); OWL 2 EL ontologies with nominals and
disjointness spend their time before phase 1, in the pre-model search, because the canonical model
of `Dali/EL.lean` does not apply to them. Ontologies whose few non-Horn axioms block the certificate
for some names need step 5.
