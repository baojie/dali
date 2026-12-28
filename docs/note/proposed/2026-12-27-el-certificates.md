---
created: 2026-12-27 21:30 -0800
author: baojie
issue: -
context: roadmap 3.6 (L7), the 52 EL and 59 Horn DL timeouts of ORE 2015 (`docs/summary/2026-12-27-horn-count.md`)
---

# Note: checked certificates for EL subsumptions

Status: proposed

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

## Measure

The EL track of ORE 2015 at 180 s against v0.56.0 (EL 246/298 with v0.52.0), and the time of the
certificate check against the saturation. Kernel cost of the soundness proof: none at run time.
