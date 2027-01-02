# Dali Reasoner: Design Notes

> The prototype was developed as an internal lab project and migrated to this repository at v0.5.
> The history of the earlier commits (v0.1.0 through v0.5.0) is preserved in git. These notes
> were written version by version as the prototype grew; they are kept in that order.

Code references below use the current names: the Lean module is `Dali` (files `Dali/*.lean`,
formerly `ALC/*.lean`), and the executables are `dali` (examples) and `dalitest` (randomized
tests), formerly `alc` and `alctest`. The logic name "ALC" is kept where it refers to the logic.

## Prior art

The starting question was whether anyone had built OWL reasoning in Lean. A survey (December 2026)
found:

- **Lean**: the KAUST Bio-Ontology Research Group's
  [lean-sroiq-sdd](https://github.com/bio-ontology-research-group/lean-sroiq-sdd) formalizes the
  soundness and completeness of EL/ELK reasoning. The preprint
  [arXiv 2608.17741](https://arxiv.org/html/2608.17741v1) comes with a Lean 4 development for ALC
  that uses a consequence-based calculus and canonical-model completeness, not a tableau.
  facebookresearch/atlas-lean has a planning page for an ALC tableau (issue #38528), not yet
  implemented.
- **Other proof assistants**: Coq has [VEL](https://arxiv.org/html/2412.08739v1), a verified OWL 2 EL
  reasoner that can be extracted to OCaml and run. Isabelle (Chaabani et al.) and PVS
  (Hidalgo-Doblado et al.) each have a verified ALC tableau.
- **Gap**: no proof assistant has a fully verified reasoner for SROIQ (OWL 2 DL).
- **Addendum**: two papers were missed in the first pass.
  [arXiv 2612.07506](https://arxiv.org/abs/2612.07506) (KAUST, 2026-12-04) presents KM, an OWL 2 DL
  reasoner written by coding agents: about one million lines of Rust plus Lean 4, outperforming
  Konclude on ORE 2015, with Lean proofs for parts of the procedure but no full verification. Baobab
  (arXiv 2608.17741, same group) proves soundness of a consequence-based calculus for ALCHOQ. The
  "gap" above still stands (nothing is fully verified), but building an OWL 2 DL reasoner with agents
  has already been done, at a much larger scale.

The project started as an experiment, beginning with ALC.

## v0.1: ALC

### Syntax and semantics

```lean
inductive Concept where
  | top | bot | atom (a : String) | neg (c : Concept)
  | and (c d : Concept) | or (c d : Concept)
  | ex (r : Role) (c : Concept) | all (r : Role) (c : Concept)

structure Interp where
  Δ : Type
  conc : String → Δ → Prop
  role : Role → Δ → Δ → Prop
```

`c.sem I x` is the Tarski semantics: "x belongs to concept c". `Satisfiable` and `Subsumes`
(subsumption, C ⊑ D) are defined directly from it. Both are mathematical statements about **all
interpretations** and do not depend on the reasoner. `subsumes_iff` proves C ⊑ D ⇔ C ⊓ ¬D is
unsatisfiable.

### The reasoner: every answer carries a proof

The textbook ALC tableau works like this: at a node, decompose ⊓ and branch on ⊔; close the branch
on ⊥ or when A and ¬A both occur. If there is no clash, each ∃r.C creates an r-successor whose label
is C plus every D from the ∀r.D in the node, and the procedure recurses.

Correctness has two directions, guaranteed by two different means:

| Answer | Guarantee | In Lean |
|---|---|---|
| Unsatisfiable (subsumption holds) | **Proof**: once the tableau closes, no element of any interpretation satisfies the input | `tab_sound` |
| Satisfiable (subsumption fails) | **Certificate check**: the reasoner builds a finite tree model along the way, and the original concept is re-evaluated on it; the model checker is proved correct | `holds_iff` |

The interface `isSat c : Verdict c` combines both directions. The proof is in the type of the
result: `.unsat (h : ¬ Satisfiable c)` or `.sat m (h : Satisfiable c)`. The reasoner itself may
have bugs, but a wrong answer cannot produce such a proof. This is much less work than verifying the
whole reasoner (which would also require completeness and termination), and the guarantee is just as
strong: every answer that is given is correct.

Termination is not proved. The reasoner runs on fuel `(size + 2)²` and honestly returns `unknown`
when it runs out of fuel.

### TBox

Only definitorial, acyclic TBoxes (A ≡ C) are supported, by unfolding: defined names are replaced by
their definitions. `unfold_sem` proves that in any interpretation satisfying the TBox, unfolding
preserves the semantics. So when `isSubT` answers "yes", it carries a proof `SubsumesT` about all
models of the TBox. When it answers "no", it gives a counter-model for the unfolded concept. Deriving
"T does not entail this subsumption" from that also needs acyclicity, which v0.1 does not formalize.

### Reasoning results as theorems

```lean
theorem grandmother_parent : SubsumesT T grandmother parent :=
  (isSubT T grandmother parent).sound (by decide)
```

`decide` makes the Lean kernel actually run the reasoner, and `sound` turns "the reasoner says yes"
into a mathematical statement. `#print axioms` shows that these theorems depend only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry` and no
`native_decide`, so the compiler need not be trusted. A false statement ("every parent is a
mother") is rejected by the kernel.

### Example: the family ontology

The ontology is taken from Chapter 2 of *The Description Logic Handbook*. The primitive concepts are
Person and Female; the roles are hasChild and hasHusband:

```
Woman ≡ Person ⊓ Female                Father ≡ Man ⊓ ∃hasChild.Person
Man ≡ Person ⊓ ¬Woman                  Parent ≡ Father ⊔ Mother
Mother ≡ Woman ⊓ ∃hasChild.Person      Grandmother ≡ Mother ⊓ ∃hasChild.Parent
MotherWithoutDaughter ≡ Mother ⊓ ∀hasChild.¬Woman
Wife ≡ Woman ⊓ ∃hasHusband.Man
```

`lake exe dali` answers 8 questions. Five, such as "every grandmother is a parent", "men and women
are disjoint" and "a mother without daughters has no daughter", are answered "yes", each with a
proof. Three, such as "is every parent a mother?", are answered "no" with a printed counter-model,
for example:

```
Q: If someone has a child who is a man and a child who is a woman, do they have a child who is both?
A: No. Counter-model (the root x belongs to the first concept but not the second):
    x : (nothing)
      —hasChild→ x1 : Female, Person, Woman
      —hasChild→ x2 : Person, Man
```

### Size and tests

633 lines of Lean, of which the tableau and the two soundness proofs take about 280. `lake build`
finishes in a few seconds. On 3000 random concepts (nesting depth 6, 3 atomic concepts, 2 roles):
2885 satisfiable, all models passed the check; 115 unsatisfiable, all with proofs; 0 out of fuel.

### Lessons

- **Certificate checking is cheaper than proving completeness.** Proving the satisfiable direction
  would need Hintikka sets, model construction and termination, several times the work of
  soundness. "Build a model, then check it" takes a few dozen lines. VEL in Coq is fully verified,
  and its authors found two errors in the completeness proof of the original paper while doing so.
  Full verification has value, but an experiment does not need it from the start.
- **Lean's `split` is awkward on a `match` with overlapping patterns.** In `tab`, "move the remaining
  concepts to done" is a wildcard branch; calling `split` before `n+1` is simplified creates spurious
  cases. Doing `cases` on the concrete constructors first and then `simp only [tab]` works.

## v0.2: SH

This version moves from ALC to **SH**: general TBoxes, a counter-model certificate for the TBox
case, role hierarchies and transitive roles. New code is in `Dali/KB.lean`, `Dali/Graph.lean`,
`Dali/SH.lean` and `Dali/Ancestry.lean`. The v0.1 files are unchanged and both interfaces remain
usable.

| Addition | Approach | Correctness |
|---|---|---|
| Knowledge base `KB` | Definitions A ≡ C (cycles allowed), general GCIs C ⊑ D, RBox (r ⊑ s, Trans(t)) | Semantics `KB.Models`: every axiom holds |
| General GCIs | Internalization for GCIs with a non-atomic left side: add nnf(¬C ⊔ D) to every new node | `tconc_sound` |
| Absorption | GCIs with an atomic left side, and definitions, are expanded only when A (or ¬A) enters a label (lazy unfolding) | `lazy_sound` |
| Blocking | Subset blocking: a saturated node whose label is contained in some ancestor's label is not expanded | No proof needed: it can only make the reasoner say "unsatisfiable" less often |
| Role hierarchy H | Super-role closure `sups`; the successor of ∃r receives every ∀s with r ⊑* s | `sups_sound` |
| Transitive roles | ∀⁺ rule: if r ⊑* t ⊑* s and t is transitive, the successor receives ∀t.D | A part of `succLabel_sound` |
| Counter-models | Unravel the tree into a finite graph: blocked nodes are folded into their ancestors, transitive edges are added, defined names are recomputed from their definitions | `Graph.check_sound`: the graph satisfies **all** axioms of the KB |

`tabK_sound` generalizes v0.1's `tab_sound` with almost the same structure. The additions are three
lemmas: internalized GCIs, concepts added by absorption, and successor labels all hold in any model
of the KB. None of the optimizations (absorption, skipping already satisfied ⊔, deduplication,
blocking) needs a separate soundness proof.

The satisfiable side is stronger than in v0.1. In v0.1 a counter-model under a TBox was only a
counter-model for the unfolded concept; now it is a model of the whole KB, checked by the kernel, so
"K ⊭ C ⊑ D" is a theorem too (`KSubVerdict.refute`).

**Example**: the ancestry ontology (`Dali/Ancestry.lean`) contains Person ⊑ ∃hasParent.Person
(cyclic, with only infinite tree models; blocking folds it into a single node with a self-loop),
∃hasChild.Person ⊑ Parent (non-atomic left side), hasParent ⊑ hasAncestor, and Trans(hasAncestor).
Seven questions: Person is satisfiable (with a model); of the other 6 subsumption questions, 4 are
"yes" and 2 are "no", all with proofs. The family ontology run on the new reasoner gives the same 8
answers as v0.1.

Counter-models sometimes look odd: the counter-model for "is every parent a mother?" is a man who is
his own child. That is a legitimate model in ALC. Excluding it needs SROIQ's irreflexive roles (Irr)
or inverse roles with number restrictions, which is where the next versions go.

**Tests** (`lake exe dalitest`): on 3000 random concepts over the empty KB, the old and new reasoners
agree on every one. On 3000 random concepts over random KBs (two GCIs, random r ⊑ s and Trans(s)):
2691 satisfiable (all models passed the check, largest 41 nodes), 309 unsatisfiable (with proofs),
0 out of fuel.

**Size**: 1449 lines of Lean (v0.1: 633). A clean `lake build` takes 44 seconds on a large server.

**Lessons**:
- The benefit of certificate checking is even clearer here. Model construction after blocking
  (cycles, transitive closure, recomputing defined names) is the most intricate part of tableau
  theory. Not a single line of proof was written for it; everything is left to `check`. If the
  construction is wrong, the worst outcome is an "unknown" answer.
- Optimizations are decoupled from soundness: as long as each rule only adds things that already hold
  in every model, optimizations can be added freely. This is why absorption could be added directly.

## v0.3: SHI

From this version on, each new piece of expressivity is a separate release. This one adds inverse
roles **I**, moving from SH to **SHI**. New code is in `Dali/SHI.lean` and `Dali/Kin.lean`, with
small changes to `KB.lean` and `Graph.lean`; the v0.1 and v0.2 interfaces still work.

**How inverse roles are written**: the concept syntax is unchanged. As with OWL's
`InverseObjectProperties`, the RBox declares two role names as inverses
(`inv := [("hasChild", "hasParent")]`), meaning r(x, y) if and only if s(y, x). Since r⁻ can always
be given a fresh name declared as the inverse of r, the expressivity is exactly SHI.

**Why a new engine**: v0.2's `tabK` recurses node by node; children are created only after the parent
is finished, and a child never modifies its parent. With inverse roles, ∀hasParent.D on a child
requires the parent to satisfy D, so the parent can gain new concepts after its children are built,
which node-by-node recursion cannot handle. One idea was to let the child "send back" concepts to the
parent, but when that happens inside one branch of a ⊔, it only holds in that branch, and soundness
becomes unclear. So the engine switched to the textbook approach: the state is the whole completion
graph, each step picks one applicable rule, ⊔ branches into two, and backtracking is global.

| Component | Approach | Correctness |
|---|---|---|
| Completion graph `CG` | Two tables: facts (i, C) and tree edges (i, r, j) | Invariant `CG.Inv`: a map π from nodes to model elements under which all facts and edges hold |
| Rule justification `Why` | Every concept added to a node carries a justification: ⊓, absorption, ∀ downward (`allF`), ∀ upward (`allB`), ∀⁺ downward and upward | `why_sound`: if the justification holds, the added concept holds under π |
| One step `exec` | Check the justification, then execute; ⊔ branches into two; ∃ creates a new node (π extended to the witness element) | `exec_sound`: a single branch preserves the invariant; of two branches, at least one does |
| Search `run` | The right branch is tried only if the left one is unsatisfiable | `run_sound`: if it says "unsatisfiable", the initial graph is not realizable. **Holds for any `find`** |
| Rule finder `findAct` | Clashes first, then deterministic rules, then ⊔, then ∃; equality blocking | No proof needed |
| Two-way role closure `upF`/`upB` | Which s(x,y) and which s(y,x) follow from r(x,y): go up along ⊑, flipping the edge at each inverse pair | `upF_sound`, `upB_sound` |
| Inverses of transitive roles | The inverse of a transitive role is transitive (`transAll`) | `transAll_sound` |
| Counter-models | Unravel the finished graph: a blocked node is folded into the ancestor that blocks it and its subtree is dropped; graph edges can be read backward | `Graph.check_sound`, with one more check: each pair of inverse roles really is inverse |

**The v0.2 lesson is applied more thoroughly here**: soundness depends only on the justifications that
`exec` checks, and `run_sound` holds for any rule-selection function. The blocking condition, the
rule order, and when to consider the graph "complete" all live in `findAct`, without a single line of
proof. If `findAct` is wrong, the worst cases are proposing an invalid step (`exec` rejects it and the
answer is "unknown") or producing a model that fails the check (also "unknown"). This division of
labor pays off when moving to Q and O: rules such as node merging and nominals only need one more
justification in `Why`/`Act` and a proof that it preserves the invariant.

**The tests caught a bug**: in the first random SHI test, 17 models failed the check. The ∀⁺ rule only
recognized declared transitive roles and missed that s⁻ is transitive when s is. The checker stopped
the error; the reasoner answered "unknown" and never answered wrongly. After adding `transAll`,
everything passed. This is exactly what the split "model construction unproved, checking proved" is
for.

**Example** (`Dali/Kin.lean`): the ancestry ontology plus two inverse pairs, hasChild ≡ hasParent⁻
and hasDescendant ≡ hasAncestor⁻. Three "yes" answers all need inverse roles: "if all parents of
someone's child are noble, that person is noble" (∀ propagated to the parent node); "if all ancestors
of someone's grandchild are noble, that person is noble" (inverse roles, role hierarchy and
transitivity together, propagated up two levels); "if a child's child is a person, there is a
descendant who is a person". Two "no" answers with counter-models: "if someone has a noble child, are
they noble?" and "does every person have a child?". On the same KB, the v0.2 reasoner cannot prove
the first one (recorded as an `example` in `Kin.lean`).

**Tests** (`lake exe dalitest`): the two v0.2 groups are unchanged; two groups are new. On random KBs
without inverse roles, the old and new engines agree on all 3000 cases. On random KBs with inverse
roles (r⁻ and s⁻ as inverses, random r ⊑ s and Trans(s)), 3000 cases: 2698 satisfiable (all models
passed the check), 302 unsatisfiable (with proofs), 0 out of fuel. A separate run of 10,000 cases with
a different seed and depth 5 (not included in the test program; 32 seconds) gave 9064 satisfiable,
936 unsatisfiable, and no "unknown" answers.

**Size**: 2139 lines of Lean (v0.2: 1449). A clean `lake build` takes about 10 seconds on a 30 GB
workstation.

## v0.4: SHIQ

This version adds qualified number restrictions **Q**: ≥n r.C (at least n distinct r-successors in C)
and ≤n r.C, moving from SHI to **SHIQ**. The concept syntax changes (`Concept` gets two new
constructors), so every file is touched a little. The new rules are added to the v0.3
completion-graph engine (`Dali/SHI.lean`).

**Semantics**: ≥n r.C means "there is a duplicate-free list of length at least n, each element an
r-successor in C"; ≤n r.C means "every such duplicate-free list has length at most n". This avoids a
counting function and makes the NNF conversion (¬≥(n+1) ≡ ≤n) easy to prove. On finite graphs the
semantics counts (`Graph.holds`), and `holds_iff` proves the two agree, using
`List.Nodup.length_le_of_subset` from the core library.

| Addition | Approach | Correctness |
|---|---|---|
| Inequality list `neq` | The completion graph also records pairs (i, j): i and j are distinct elements | One more invariant: π i ≠ π j |
| ≥ rule | Create n successors at once, pairwise unequal | π extended over the duplicate-free list given by the semantics (`geNodes_inv`) |
| ≤ rule (merge) | When more than n r-neighbors are in C, pick two, a and b, not recorded as unequal, and **branch**: merge b into a, or record a ≠ b | Case split on whether π a = π b: if equal, what is copied from b to a still holds (`merge_inv`); if not, the inequality holds |
| choose rule | With ≤n r.C on x, decide for each r-neighbor of x whether it is in C or ¬C, branching in two | Excluded middle |
| ≤ clash | n+1 pairwise unequal r-neighbors in C together with ≤n r.C | Pigeonhole principle: they map to n+1 distinct elements, contradicting ≤n |
| Blocking | With ≤ present, use **pairwise blocking**: a node is blocked only if it, its parent and the edge between them match some pair of ancestors | No proof needed |
| Counter-models | Two unravelings: fold blocked nodes into their ancestors, or keep each as its own point and copy the ancestor's outgoing edges; use whichever passes the check | `Graph.check_sound` |

The v0.1 and v0.2 engines do not know number restrictions and treat them as unexpanded concepts,
which does not affect soundness. The v0.1 tree-model checker is proved only for concepts without
number restrictions (`holds_iff` gains a hypothesis `qfree`), and answers "unknown" when it meets
one.

**Why merging is easy to prove**: in textbooks, merging is the most troublesome rule (relabeling,
redirecting edges, pruning subtrees, updating inequalities). Here it is split into two branches: one
assumes a and b are the same element, the other that they are not. In the first branch, the facts,
edges and inequalities of b are copied to a, and the old ones are not deleted. The copies obviously
hold under π; deletion only matters to the rule finder (b is marked "merged" and `findAct` ignores
it). Pruning subtrees likewise only means the rule finder stops looking at those nodes, and needs no
proof.

**Problems found by testing**:

1. The first random Q test hung on one case. The ≥ rule checked "there are already n pairwise unequal
   neighbors" greedily, and a bad order missed some, so it kept creating new nodes. The fix starts the
   greedy selection from each node and takes the maximum. This code is in the rule finder; it affects
   termination, not soundness.
2. A batch of models failed the check. Every one was of the same kind: every node must have a
   predecessor, while predecessors are limited to at most one (e.g. A ⊑ ∃r⁻.C, A ⊑ ≤1 r.⊤). Such
   KBs have only infinite tree models or need specially constructed cycles. Starting from a blocked
   tree, folding into an ancestor adds an extra predecessor, and copying outgoing edges gives the
   ancestor's successors extra predecessors. This comes from SHIQ lacking the finite model property;
   it is not a bug. The reasoner answers "unknown", never wrongly. With the second unraveling, 15 of
   3000 random cases (0.5%) remain.
3. A differential test that replaces ∃/∀ by ≥1/≤0 (same semantics, so the answers must agree)
   initially had 45 cases where one side answered "unknown". After ∀s.C becomes ≤0 s.¬C with s
   transitive, the ∀⁺ rule only recognizes ∀, so ≤0 does not propagate along the transitive chain.
   SHIQ already requires number restrictions to use only simple roles (no transitive sub-roles). With
   the conversion restricted to simple roles, all 3000 cases agree, with no "unknown" answers.

**Example** (second half of `Dali/Kin.lean`): the v0.3 KB plus Person ⊑ ≤2 hasParent.⊤ and
Male ⊓ Female ⊑ ⊥. Four "yes" answers: a person cannot have three distinct parents; someone with a
male parent and a female parent has at least two parents; someone with only one child, among whose
children there is a male one and a noble one, has a male noble child (merging); if a parent has only
one child and that child is noble, then no non-noble person is their child (inverse roles and number
restrictions together: the person is a child of the parent, who has only one child, so the person is
that noble child). One "no" answer with a counter-model: having two children who are persons does not
imply having two daughters.

These theorems are proved with `decide +kernel` (`decide` hits the elaborator's recursion depth
limit). The proof term is the same as with `decide`: the kernel runs the reasoner itself.

**Tests** (`lake exe dalitest`, 15 seconds on a 30 GB workstation): the first four groups give results
identical to v0.3. Two groups are new. The differential test replacing ∃/∀ by ≥1/≤0 on simple roles:
all 3000 cases agree. Random SHIQ KBs (with random A ⊑ ≤1 r.⊤ or ≤1 r⁻.⊤ added) and 3000 random
concepts with ≥n and ≤n (depth 3): 2785 satisfiable (all models passed the check), 200 unsatisfiable
(with proofs), 0 out of fuel, 15 models failed the check (item 2 above).

**Where the time goes**: at concept depth 4 with models of hundreds of nodes, some cases take tens of
seconds, mostly in model checking. `Graph.holds` is not memoized: a concept nested k levels deep is
evaluated n^k times on a graph with n nodes, and `roleB` scans all edges each time. Speeding it up
means changing the verified checker (for example, computing the extension of each subconcept bottom
up), which is left for later.

**Size**: 2674 lines of Lean (v0.3: 2139). A clean `lake build` takes about 90 seconds on a 30 GB
workstation, mostly the kernel running the reasoner in `Kin.lean`.

## v0.5: SHOIQ

This version adds nominals **O**: the concept {a} contains exactly the element a. The logic moves
from SHIQ to **SHOIQ** (OWL 1 DL). Nominals also provide ABoxes: "a is in C" is written {a} ⊑ C, and
"a is related to b by r" is written {a} ⊑ ∃r.{b} (`KB.inst`, `KB.rel`). Instance checking is
K ⊨ {a} ⊑ C, and consistency checking is satisfiability of ⊤ under K.

| Addition | Approach | Correctness |
|---|---|---|
| Semantics | Interpretations get `nm` (which element an individual name denotes); a model of a KB must also satisfy `NomOK`: each individual name denotes exactly one element | Definition |
| Initial graph | Each individual name mentioned in the KB or the concept starts with its own node (label contains {a}) | π maps it to the element a denotes (`init_inv`, using `Classical.choose`) |
| Nominal merge | When two node labels both contain {a}, **merge directly**, without branching | The uniqueness in `NomOK` gives π i = π j; then v0.4's `merge_inv` applies |
| Absorption | GCIs whose left side is {a} (ABox assertions) are also absorbed: the right side is added only when {a} enters a label | Same as atomic absorption; `lazy_sound` gains one case |
| Blocking | Nodes whose labels contain an individual name are never blocked and never block others | No proof needed |
| Counter-models | The graph has one more table: which node each individual name denotes | `check` verifies one more condition: these nodes are in the graph, so `NomOK` holds |

The v0.4 merge rule saves work again: a nominal merge is just "the π a = π b branch", and that branch
is the only possible one, so no branching is needed and the proof is three lines.

**Not done**: the NN rule, the hardest rule of SHOIQ. When nominals, inverse roles and number
restrictions interact (for example, individual a has at most 2 r⁻-predecessors while many blockable
nodes in the tree point to it), this rule "names" the neighbors of a; it is needed for completeness
and termination. Leaving it out does not affect soundness: in such cases the reasoner answers
"unknown" or runs out of fuel.

**UNA**: OWL does not assume that different names denote different individuals. The first version of
one example read "Dan's parents Ed and Fred are both male, and a person has at most two parents, so
all of Dan's parents are male", and the reasoner answered "no". That answer is correct: Ed and Fred
may be the same person, and Dan can then have a second parent who is not male. Only after stating
{Ed} ⊑ ¬{Fred} explicitly is the answer "yes". Both are written as theorems
(`dan_needs_distinct` and `dan_parents_male`).

**The effect of absorption is clearest in this version.** When the individual examples were first
written as theorems (the kernel running `decide`), they exhausted the 30 GB of memory on the
development workstation and the process was killed. Measured one at a time on a large server, the
theorem "all of Dan's parents are male" alone used over 200 GB and still did not finish (it was
stopped). There were two causes:

1. ABox assertions are written {a} ⊑ C, but the reasoner only absorbed GCIs with an atomic left side.
   So every ABox assertion was internalized as ¬{a} ⊔ C on **every** node, and backtracking exploded
   combinatorially.
2. In the small TBox, ∃hasChild.Person ⊑ Parent and Male ⊓ Female ⊑ ⊥ have non-atomic left sides and
   were internalized in the same way.

Cause 1 is the reasoner's job: GCIs whose left side is a nominal are now absorbed too (C is added
only when {a} enters a label); the proof is the same as for atomic absorption, three lines. Cause 2 is
handled by rewriting the TBox: Male ⊑ ¬Female; and, with inverse roles,
∃hasChild.Person ⊑ Parent is equivalent to Person ⊑ ∀hasParent.Parent. Measurements on the large
server (all 8 theorems checked together):

| Formulation | Time | Memory |
|---|---|---|
| No absorption (first draft of v0.5) | Over 200 GB for a single theorem; did not finish | — |
| Nominal absorption, TBox not rewritten | 78 s | 7.5 GB |
| Nominal absorption, TBox rewritten | 3.5 s | 0.8 GB |

The reasoner cannot yet perform rewrites like cause 2 by itself (binary absorption, role absorption);
that is the first optimization on the roadmap.

**Tests** (`lake exe dalitest`, 8 groups with 24,000 cases in total, about 65 seconds after
compilation): the first 6 groups give results identical to v0.4. Two groups are new:

- **ABox comparison**: a random SHI KB (without individuals) extended with a : C, b : D and
  (a, b) : r is consistent if and only if C ⊓ ∃r.D is satisfiable. Of 3000 cases, 3000 agree and 0
  disagree.
- **Random SHOIQ**: the v0.4 random SHIQ KBs plus b : E, with {a}, {b}, ¬{a}, ≥n and ≤n appearing at
  random in the concepts. Of 3000 cases: 2520 satisfiable (all models passed the check), 464
  unsatisfiable (with proofs), 0 out of fuel, 16 models failed the check (one more than in v0.4; not
  analyzed individually; these cases are answered "unknown", never wrongly). The largest model has
  222 nodes.

## v0.6: absorption

This version adds no expressivity; it is the first optimization taken from established reasoners,
Horrocks–Tobies absorption as in Pellet's `TgBox.absorbTerm`. New code is in `Dali/Absorb.lean`.

**Motivation.** The v0.5 measurements: GCIs with complex left-hand sides were internalized, so
every node carried a disjunction for each of them, and backtracking over those disjunctions was
what made the kernel run out of memory. The workaround was to rewrite the TBox by hand.

**The procedure.** A GCI C ⊑ D is read as a set S = {nnf C, nnf ¬D} with the meaning "no element
belongs to all of S" (`Absorb.Bad`). The set is rewritten until something can be emitted:

| S contains | Move | Emitted or continued with |
|---|---|---|
| ⊥ | stop | nothing (the axiom is trivial) |
| ⊤ | drop it | S∖{⊤} |
| {a} | nominal absorption | {a} ⊑ ¬⊓(S∖{a}) |
| A, primitive | atom absorption | A ⊑ ¬⊓(S∖{A}) |
| A or ¬A, with A ≡ E | unfold | E, resp. nnf ¬E, in place of A |
| C ⊓ D | flatten | C and D in place of C ⊓ D |
| C ⊔ D | split (at most 4 deep) | both S∖{C ⊔ D} ∪ {C} and ∪ {D}; kept only if both are absorbed |
| ∃r.C, s the inverse of r, C contains a trigger | role absorption | {C, ∃s.⊓(S∖{∃r.C})} |
| ∃r.C or ≥n r.C (n ≥ 1) | domain absorption | "every node with an r-neighbor gets ¬⊓S" |
| otherwise | internalize | ⊤ ⊑ ¬⊓S |

The order follows Pellet: nominal, atom, unfold, flatten, split, role, internalize. For example
∃hasChild.Person ⊑ Parent becomes {∃hasChild.Person, ¬Parent}, then by role absorption
{Person, ∃hasParent.¬Parent}, then Person ⊑ ∀hasParent.Parent: exactly the hand rewrite of v0.5.
Male ⊓ Female ⊑ ⊥ becomes Male ⊑ ¬Female. Definitions, and GCIs whose left-hand side is an atom
or a nominal, are absorbed as before.

**Proof.** Only one fact is needed: every emitted axiom holds in every model of the KB. As with
the tableau, a heuristic `pick` proposes each move and `absorbRun` checks it; `absorbRun_sound`
holds for every `pick`. Each move preserves `Bad`: dropping ⊤ and flattening are trivial;
unfolding uses the definition; a split preserves `Bad` on both halves; role absorption uses that
s(y, x) implies r(x, y) (`upB_sound`). Emission is sound for any member t of S (t ⊑ ¬⊓(S∖{t})
follows from `Bad`), and domain and internalized axioms hold everywhere. In the tableau, the
absorbed TBox `TB` replaces `KB.lazy` and `KB.tconc`; the new justification `Why.dom` (i has an
r-neighbor, and C was absorbed into the domain of r) needs `nbr_sound` and three lines. The
checker is unchanged: "satisfiable" answers are still models of the original KB.

**Two mistakes caught by the tests.**

1. Role absorption first accepted any s with r ∈ upB(s), i.e. s ⊑ r⁻ rather than s = r⁻. That is
   sound (∀s is weaker than ∀r⁻), but loses the r-edges that do not come from s, and 8 models of
   the random SHI group failed the check. Requiring both r ∈ upB(s) and s ∈ upB(r) fixed it.
2. Splitting disjunctions unconditionally made one random SHIQ case run out of time. The GCI
   ≤0 r⁻.C ⊑ ≥1 r.B ⊓ ≤0 r.B (whose right-hand side is contradictory) used to be one internalized
   disjunction ≥1 r⁻.C ⊔ (≥1 r.B ⊓ ≤0 r.B), whose second disjunct clashes at once. Split, it became
   two disjunctions, and the clash showed only for a combination of choices; chronological
   backtracking then tried exponentially many combinations. Splits are now kept only if both
   halves are absorbed. Dependency-directed backjumping would remove this pitfall.

**Measurements** (30 GB workstation, `lake env lean Dali/ABox.lean`, all 8 theorems):

| Formulation | v0.5.1 | v0.6.0 |
|---|---|---|
| TBox as stated (∃hasChild.Person ⊑ Parent, Male ⊓ Female ⊑ ⊥) | 210 s, 7.4 GB | 7.2 s, 0.75 GB |
| TBox rewritten by hand | 6.8 s, 0.74 GB | — |

`Dali/ABox.lean` now uses the TBox as stated. `dalitest` takes 58 s instead of 79 s. The counts
change in two groups only: random SHIQ goes from 15 to 8 failed model checks, random SHOIQ from 16
to 19. All are of the known kind (≤1 together with an ∃ in the opposite direction); absorption
changes the shape of the completion graph and hence which inputs land there.

## v0.7: KRSS and the DL'98 TBox benchmark

**Reading KRSS** (`Dali/KRSS.lean`). The DL'98 TBox benchmark (Horrocks and Patel-Schneider, from
the Pellet test data) is 31 ontologies in KRSS, each with the expected classification in a `.tree`
file. KRSS is Lisp syntax, so unquoted names are case-insensitive and are read upper-cased. Roles are
read first (`:parents`, `:transitive`, `:inverse`, `:domain`, `:range`, `:feature`); a role written
`(inv r)` without a declared inverse gets a fresh name declared inverse to r. A
`define-disjoint-primitive-concept` group becomes pairwise A ⊑ ¬B axioms. One ontology
(`datamont-gcis-cd`) uses concrete domains: `(a f)` is read as ≥1 f.⊤ with f functional, and
`(min f n)`, `(max f n)` as ∀f.N for a fresh name N, so numeric interactions are not seen. Some
files are Latin-1; `dalibench` reads them byte by byte.

**Certified classification** (`Dali/Classify.lean`). Every edge of the computed hierarchy carries
evidence:

- A ⊑ B: the proof that `isSubI` returns (A ⊓ ¬B is unsatisfiable, by `run_sound`).
- A ⋢ B: a model checked by `Graph.check` against the original KB, and a node of it where A holds
  and B does not. `CModel.refute` turns the two into a proof that some model of the KB has an
  instance of A that is not an instance of B.

The search order is the usual one for tableau classifiers, without the told-subsumer shortcut: one
satisfiability test per name; then, for each name, the candidate superclasses are those names that
hold at every model node where it holds, over all models found so far (the models from
satisfiability tests and from failed subsumption tests); only candidates get a subsumption test, and
every new counter-model joins the pool. On these ontologies the pool refutes most pairs: `wines`
needs 1431 subsumption tests for 267 names (71,000 pairs).

**Rule-finder tables.** `findAct` used to recompute role closures (`upF`, `upB`) for every edge at
every step, and to search the absorbed TBox linearly. It now gets a table computed once per query
(`FCtx`): the closure of every role that occurs, the transitive roles, and the triggers grouped. The
tables are lists (no hash maps), so kernel-checked examples still reduce. `exec` is unchanged, so
nothing new needs a proof. On `bike1` this cut the time per tableau step from 0.4 ms to 0.05 ms;
`dalitest` went from 58 s to 24 s with identical counts.

**Absorbing GCIs on defined names.** Since v0.2, a GCI A ⊑ D with an atomic left-hand side has been
absorbed as a lazy-unfolding entry: add D when A is in a label. When A is also defined (A ≡ C), that
is incomplete: in the model A holds wherever C holds, also at nodes whose label lacks A, and the
model check fails there (`bio`). Such GCIs now go through `absorbRun`, which unfolds A into C.

**Results** (300 s per ontology, one core each):

| Ontology | Names | Entries correct | Time |
|---|---|---|---|
| people, pdwq | 7, 19 | 18/18, 17/17 | < 0.1 s |
| ckb-roles, datamont-roles, wisber-roles, wisber-gcis | 79–140 | all | 0.2–3.5 s |
| datamont-gcis, datamont-gcis-cd, fss-roles, wines | 132–267 | all | 4–7 s |
| embassi-1, umls-1, modkit, uml-1 | 299–495 | all | 18–46 s |
| veda-all, bio | 46, 20 | all | 71 s, 139 s |
| embassi-2 | 727 | 657/657 | 205 s |
| ckb-gcis | 79 | 75/81 | 4 s |
| bike1–9, embassi-3, fss-gcis, platt, uml-2 | | no answer in 300 s | |

In `ckb-gcis` the six differing entries all come from one equivalence. LICENSED-VEHICLE is defined
as VEHICLE ⊓ ≥1 LICENSE, and VEHICLE's definition includes ≥1 LICENSE, so the two are equivalent.
The expected tree lists them as distinct, and Dali Reasoner proves the equivalence. (In
`ckb-roles`, with the same two definitions, the tree omits LICENSED-VEHICLE.) The comparison
restricts computed sets to the names the `.tree` file mentions: the trees leave out synonyms such
as `(define-concept aktiengesellschaft ag)`.

The ontologies without an answer are slow because of backtracking, not because of steps that cost
too much. For one bike1 concept, the tableau takes 7130 steps to build a 31-node model, because
it backtracks chronologically. Semantic branching (adding ¬C to the second branch of C ⊔ D) was
tried. It halved the time on the slowest `bio` tests but did not change which ontologies finish,
and it was left out to keep the random-test baselines. The next step is dependency-directed
backjumping.

## Known limitations

- **Termination and completeness are not proved.** The reasoner runs on fuel and answers "unknown"
  when it runs out; removing the fuel would require proving that the tableau always produces an
  answer.
- **Cyclic definitions**: recomputing defined names from their definitions on a counter-model may not
  converge; the reasoner then answers "unknown".
- **Number restrictions** are handled only on simple roles, and the reasoner does not check that roles
  used in number restrictions are simple.
- **No finite model property for SHIQ/SHOIQ**: some satisfiable inputs have only infinite models or
  models that neither unraveling finds; these are answered "unknown" (about 0.5% of the random SHIQ
  and SHOIQ tests).
- **The NN rule has no completeness proof** (see v0.12): inputs combining nominals, inverse roles and
  number restrictions may still be answered "unknown" or run out of fuel.
- **Model checking is slow** on deep concepts and large models (see v0.4).

## Roadmap

The order in which the standard test suites are taken on, and what each needs, is in
[`2026-12-19-test-suite-plan.md`](2026-12-19-test-suite-plan.md).

1. **The rest of SROIQ (OWL 2 DL)**: owl:topDataProperty, user-defined datatypes and the remaining
   datatypes and facets.
2. **Faster model checking**: compute extensions bottom up in `Graph.holds` and use adjacency lists in
   `roleB`; both need new proofs.
3. **An OWL parser**: read OWL functional syntax, so that the reasoner can run the W3C OWL 2
   conformance tests and the rest of the Pellet test data (KRSS and the DL'98 TBox benchmark are
   done, see v0.7).
4. **Further search optimizations**: tune semantic branching and caching, add model merging
   and classification using told subsumers. Absorption (v0.6) and dependency-directed
   backjumping (v0.9) are implemented; the remaining DL'98 timeouts need more work.
5. **Completeness and termination proofs**, which would remove the fuel and the "unknown" answer.

## v0.8: Stage 1, KRSS and DIG test suites

Stage 1 adds input and test infrastructure without changing search, `exec`, `run`, or any
soundness theorem. `Dali/XML.lean` reads XML fragments with elements, quoted attributes,
text, comments and the XML declaration; it rejects DTDs, namespaces and unknown entities.
The five predefined XML entities are decoded and escaped by the printer. Files are decoded
as UTF-8, falling back to Latin-1 for historical fixtures.

`Dali/DIG.lean` maps concept declarations, inclusions, equality, disjointness, role inclusions
(`impliesr`, or binary `parent`), transitivity and functionality into the existing KB.
Concepts include Boolean connectives, existential/universal restrictions, and qualified
cardinalities. Inverse role expressions use separate forward/inverse name encodings; even
input names beginning with the encoding characters cannot collide. A sorted role inventory
preserves unused roles through printing. Unknown tags, attributes, malformed shapes and
unsupported features fail explicitly, before any reasoning.

DIG `subsumes` gives the superclass first. The runner reverses its arguments for `isSubI`;
satisfiability uses `isSatI`. Both return their existing proof-bearing verdicts, including
checked models for negative subsumption answers. Before reasoning, every supported fixture
is printed and read again and compared structurally (KB and queries). `dalireadtest` also
checks malformed XML, entities, query direction, cardinalities, inverse-name collisions,
unused roles, and unsupported input. This is validation of an unverified reader, not a proof
that its translation implements DIG semantics.

`scripts/fetch-pellet-data.sh` fetches the entire upstream test-data subtree by sparse
checkout and records its source commit under the ignored data directory. `fetch-dl98.sh`
remains a compatibility entry point. No third-party code or fixtures are vendored.
`scripts/stage1.sh` runs each query or classification in a separate process with a 300-second
default timeout, under an aggregate 12 GiB memory scope. Its Python standard-library harness
prints expected answer, actual answer, elapsed milliseconds and certificate kind, with five
summary counts: pass, wrong, unknown, timeout and unsupported. A process failure is a harness
error; it cannot be reported as a passing test. Raw logs remain under `data/stage1-results`.
DL'98 retains its detailed output and gains an aggregate memory cap and a six-job limit.

The random-test counts remain unchanged: SHIQ 2792 satisfiable / 200 unsatisfiable / 8 failed
model checks, SHOIQ 2517 / 464 / 19; all other groups also match v0.7. The demo output is
byte-identical. The six required theorem axiom audits contain only `propext`,
`Classical.choice`, and `Quot.sound`. The existing DL'98 equivalence discrepancy is documented
in `tests/known-errata.md`.

Results on Pellet test data at commit `4c7d16bd1811ec04117fa4cd96ed592c6cfa956b`, with a
300-second per-test budget:

| Suite | Pass | Wrong | Unknown | Timeout | Unsupported |
|---|---:|---:|---:|---:|---:|
| krss-tests (5 ontologies) | 5 | 0 | 0 | 0 | 0 |
| dig-test (49 queries, 27 KBs) | 45 | 0 | 3 | 0 | 1 |

All decided queries and classifications took at most 4 ms of reasoner/reader time on the
benchmark host (process startup excluded). The three unknowns are `t5/true1`, `t5f/true1`,
`t5x/true1`, described by the fixtures as non-finite-model examples. The unsupported query is
`fact1-prefixed/false1`: its tells use XML namespaces, deliberately outside Stage 1's XML
subset. It is counted and named, not silently skipped. Both Stage 1 suites have zero wrong
answers; no new test-data erratum was needed.

The DL'98 regression rerun reproduced all 18 baseline completions, with unchanged hierarchy
entry counts and zero undecided pairs in those ontologies. This includes the established
75/81 ckb-gcis data discrepancy; every other completed hierarchy matches its expected tree.

## v0.9: Stage 2, dependency-directed backjumping

Stage 2 classifies **21 of 31 DL'98 ontologies within 300 seconds**, retaining all 18 baseline
completions and adding `bike1`, `bike3`, and `platt`. There are no new hierarchy disagreements
or undecided pairs in completed classifications. **The target of 28 of 31 was not met.**
The remaining timeouts are bike2, bike4–9, embassi-3, fss-gcis, and uml-2.

Each mode was run with six concurrent jobs and an aggregate 12 GiB memory cap:

| DL'98 search mode | Pass | Wrong | Unknown | Timeout | Unsupported |
|---|---:|---:|---:|---:|---:|
| Backjumping (default) | 21 | 0 | 0 | 10 | 0 |
| With semantic branching | 21 | 0 | 0 | 10 | 0 |
| With closed-refutation reuse | 21 | 0 | 0 | 10 | 0 |

Pass includes the existing, proved `ckb-gcis` erratum (75/81 raw entries); every other completed
hierarchy matches all expected entries. The new completions are bike1: 55/55 entries in
2,479 ms; bike3: 109/109 in 199,194 ms; platt: 317/317 in 1,838 ms. No new data erratum was needed.

Each generated concept, edge, inequality and node carries a search-only set of branch
identifiers. Conjunction, lazy unfolding, existential generation, domain propagation and
universal/transitive propagation inherit their premises' labels. Merges copy source labels
and add the equality decision's dependencies; number clashes collect the bound, neighbor,
membership and inequality premises. Duplicate facts, edges and inequalities retain an
existing shorter dependency set. Initial facts have empty dependencies. A clash returns
its dependencies; closing both alternatives removes their branch identifier. Ancestors
absent from the set can be skipped if the refutation rebuilds without their decisions.

`exec`, `Why.ok`, the original chronological `run`, and `run_sound` are unchanged. The new
`Refutation` tree uses existing actions: a clash, a deterministic step, or both children of a
split. Deterministic steps record an untrusted allocation boundary that the checker ignores.
Rebuilding drops invalid steps and renumbers surviving allocations; otherwise skipping an
irrelevant allocation would invalidate later independent node references. Before returning
unsat, `runJump` checks the entire rebuilt tree against the original graph.
`Refutation.check_sound` follows from `exec_sound`; `runJump_sound` covers the new entry point.
Incorrect search metadata can lose performance or cause unknown, but cannot certify a false
answer. Satisfiable results still pass the original finite-model checker.

The experimental `searchJumpWith` options also use this boundary. Semantic branching adds
the negation of the left alternative to the right graph and encodes its proof using existing
`choose` and `br` actions. Closed-refutation reuse tries to replay the left refutation on the
right before searching it; unknowns and unchecked models are never cached. Neither option
finishes an additional ontology, so both remain disabled by default.

Semantic branching also regresses the random SHIQ counts: 2792 satisfiable / 200 unsatisfiable /
0 search unknowns / 8 model-check unknowns become **2790 / 200 / 1 / 9**. With the extra negated
alternatives, two previously checked-model answers become unknown: one during search/refutation
checking and one during model checking. The test runner calls the first bucket "out of fuel",
but it also includes invalid-step and refutation rejection; the aggregate alone does not
identify which occurred. That SHIQ group takes 160,531 ms, versus 773 ms with default options
on the same benchmark host. SHOIQ remains 2517 / 464 / 0 / 19. Closed-refutation reuse preserves
all random-test counts. The shipped default preserves every count in all 24,000 cases.

The DL'98 runner now includes names mentioned only in expected parent/child lists. Previously,
`bike1` classified only 55 names including TOP/BOTTOM, producing apparent disagreements in
21 of 55 entries because primitive names were omitted. The corrected inventory classifies
112 names and matches all 55 entries. This is a runner fix, not a change to KB semantics.

`dalijumptest` covers skipped splits, duplicate merge dependencies, renumbering after a skipped
allocation, successful refutation reuse, experimental certificates, forged clashes, missing
branch proofs, zero fuel, invalid actions, and primitive names without their own tree rows.
KRSS/DIG regression totals remain 5/0/0/0/0 and 45/0/3/0/1 (pass/wrong/unknown/timeout/unsupported).
The demo is byte-identical. All six required theorems and both new soundness theorems list only
`propext`, `Classical.choice`, and `Quot.sound`.

A focused bike1 / C41 probe reduces **7,130 rule proposals to 267**. Interpreted search times
are 12,790 ms for chronological search and 431 ms for backjumping. Semantic branching and
refutation reuse also take 267 proposals (422 ms and 420 ms). These measure search alone;
the normal reasoner/classifier supplies the proof-bearing final answers. Reproduce with:

```sh
systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 \
  lake env lean --run scripts/backjump-probe.lean jump data/dl98/tbox/bike1.tkb C41
```

Replace `jump` with `old`, `semantic`, or `cache`; each `step` line is one rule proposal.
The local random-test group times total 18,245 ms before the change and 14,742 ms after it,
with all verdict counts and largest-model sizes unchanged. These are single-run measurements
on a shared machine; proposal counts give the more direct measure of the search change.

## v0.10 — OWL 1 reasoning tests

### Reading the documents

The unverified Python front end uses the standard library. `scripts/rdfxml.py` expands
namespaces and internal XML entities, resolves relative IRIs against the document IRI and
nested `xml:base` values, and produces RDF triples. Typed nodes contribute a type triple.
Collections expand to first/rest cells ending at rdf:nil. The reader distinguishes shared
node IDs from generated blank nodes and preserves language tags and literal datatypes.
The printer emits flat descriptions with explicit references, including the list cells.
The fetched WebOnt directory has only RDF/XML files and no separate reference triple dumps.
Focused tests check hand-written triple expectations. For every supported case the runner
prints and rereads each import closure and compares both the triples and the normalized KB
and goals. Missing input documents, round-trip mismatches and worker crashes fail the run.

The manifest reader in `scripts/stage3.py` uses the levels on the test itself. A DL or Lite
level qualifies even if the test also lists Full. It follows actual imports through a local
IRI-to-file index, deduplicates cycles and scopes blank nodes by document. It never fetches
an import over the network. Premises and conclusions have separate import closures.

`scripts/owl.py` turns expressions and restrictions into concepts. A named class with a
constructor contributes an equivalence, expanded to two GCIs. It maps instance assertions
to nominal GCIs, property assertions to existential restrictions, equality and difference
to nominal inclusion and disjointness, and AllDifferent to pairwise differences. Anonymous
premise individuals get local names. A tree of anonymous conclusion individuals becomes
nested existentials. Sharing or a cycle in such a conclusion requires more than this encoding.

For an object property r with domain C and range D the GCIs are ∃r.⊤ ⊑ C and ⊤ ⊑ ∀r.D.
Functionality gives ⊤ ⊑ ≤1 r.⊤. Inverse functionality uses a fresh inverse role defined in
the premises, even if only the query mentions it. Equivalence of properties gives two
inclusions, symmetry an inverse pair of a role with itself. Class and property declarations
identify the vocabulary. The object semantics do not cover entailments about annotations,
ontology headers or the existence of RDF syntax nodes. An early run dropped a conclusion
header and incorrectly accepted Ontology/003. The reader now rejects ontology-header goals
in both positive and negative tests. Datatype reasoning, including datatype properties, is
unsupported. Integer literals used to specify cardinalities are part of the object syntax.

### Proofs and witnesses

`OwlBench.lean` receives normalized JSON without the expected answer. Consistency asks
whether ⊤ is satisfiable. For entailment, `Dali/Entail.lean` checks the satisfiability of
one violation concept per conjunct. In the table, a is a fresh nominal.

| Goal | Violation at x |
|---|---|
| C ⊑ D | C ⊓ ¬D |
| r ⊑ s | ∃r.{a} ⊓ ¬∃s.{a} |
| r(x,y) implies s(y,x) | {a} ⊓ ∃r.¬∃s.{a} |
| r is transitive | ∃r.∃r.{a} ⊓ ¬∃r.{a} |

An inverse equality uses both reverse inclusions. For each role violation, an arbitrary
counterexample in a model can name the required endpoint by reinterpreting the fresh nominal.
The proof covers all concepts, including number restrictions. It preserves the KB and
the existence and uniqueness of each nominal. Thus unsatisfiability implies the goal
(`Entail.sound`). A negative verdict carries a failed conjunct, its list membership,
a graph checked against the premises, a valid node and a successful check of the violation
there. `Entail.Counterexample.refutes` uses `Graph.check_sound`, `Graph.holds_iff` and
`Entail.refute` to refute the conjunction. An unknown leaves later conjuncts available for
refutation. All positive conjuncts must have proofs. This guarantee starts at the translated
KB. The XML and OWL readers remain outside the proof.

A single ≥n expansion creates n(n−1)/2 inequalities. A pilot hit the memory cap on the
60,000-witness example. The OWL executable now budgets cardinality literals at 255, bounding
one expansion by 256 witnesses even when negation turns ≤n into ≥n+1. Larger bounds return
unknown before search, without truncation. The limit is conservative even for an upper bound
that might never expand. The core engine and the other executables are unchanged.

### Inventory and results

The Pellet data revision was `4c7d16bd1811ec04117fa4cd96ed592c6cfa956b`. All 31 Liebig
manifests ran, including the three slow cases. They define 29 positive entailments, one
consistency test and one inconsistency test. These 13 files have no manifest reference and
no inferred expected result.

`17-conclusion.owl`, `19-2.owl`, `19.owl`, `23Lite.owl`, `24.owl`, `28b.owl`, `29.owl`,
`29b.owl`, `30.owl`, `31.owl`, `32a.owl`, `32b.owl`, `7b.owl`.

WebOnt has 101 positive and 21 negative entailments, 80 consistency and 79 inconsistency
tests. The three import entailments and 22 tests of other kinds are reported separately
so every manifest appears exactly once. Each worker has 120 seconds, with four concurrent
workers sharing a 12 GiB scope. The per-test TSV files are in `data/stage3-results/`.

| Suite | Pass | Wrong | Unknown | Timeout | Unsupported |
|---|---:|---:|---:|---:|---:|
| Liebig (31) | 27 | 0 | 0 | 2 | 2 |
| WebOnt reasoning (281) | 114 | 0 | 6 | 3 | 158 |
| WebOnt import entailments (3) | 1 | 0 | 0 | 0 | 2 |
| Other WebOnt test types (22) | 0 | 0 | 0 | 0 | 22 |

Liebig 1b and 2b time out. Tests 21 and 22 require datatype properties. The WebOnt
timeouts are description-logic 209, 501 and 502. The expansion budget affects
description-logic 903, 904, 906, 907, 909 and 910. Of the 158 unsupported reasoning tests,
82 are Full-only and 66 involve datatypes (20 flagged in the manifest and 46 detected
in the graph). Four ask about annotations, two include ontology headers in their goals,
two use rdfs:Class typing and two ask about standalone RDF structures. The Lite import
entailment 011 passes, as does the cyclic import consistency test 012. The two other
import entailments are Full-only. The separate group of 22 consists of nine
NotOwlFeatureTest, seven ImportLevelTest and six OWLforOWLTest manifests.

Reproduce with `scripts/fetch-pellet-data.sh` followed by `scripts/stage3.sh`. Use
`--timeout` for the per-worker time limit and `--jobs` for one to six concurrent workers.
The runner fails on a disagreement and reports each unsupported construct by name.
The 12 focused tests use synthetic inputs and run without a checkout of the suites.

## Stage 4 (v0.11.0) — model checking and classification

A checked model can witness several satisfiability queries. The classifier searches
every node of its retained certificates before starting another tableau. For positive
subsumption answers, `told?` proves identities, bottom and top cases and projections
from conjunctions in definitions and explicit inclusions. The OWL entailment checker
shares this proof path. For negative answers on small inputs the classifier can try
overlaying two roots and recomputing transitive edges and defined names. This is a
heuristic. The combined model has to pass `Graph.check` and supply a node satisfying
the subclass and falsifying the proposed superclass. A failed attempt falls back to
ordinary search. The current limits are 64 definitions plus GCIs and 16 combined nodes.

At eight or more nodes, the checker materializes forward and backward adjacency
rows including the role hierarchy and evaluates concept extensions bottom up.
`Graph.adjacency_eq`, `Graph.extensionB_eq` and `Graph.indexedCheck_eq` prove
equivalence to the direct evaluator. The proof covers arbitrary candidate graphs.
The size threshold affects only cost. Definition iteration also stops when no label
changes. Run `lake env lean --run scripts/model-check.lean` for a classifier example,
negative controls and a timing comparison. One interpreted run took 74 and 453 ms
for direct checking at 32 and 64 nodes, versus 7 and 24 ms with the index. The
fixture uses a ring, a subrole, an inverse and qualified cardinality constraints.

### Modularity and misc

After `scripts/fetch-pellet-data.sh`, run `scripts/stage4.sh`. The default is four
workers with a 60-second limit per Lean call. Reports go to `data/stage4-results/`.
All nine modularity inputs have conclusion files. The 75 misc inputs have no common
manifest. Six have independent consistency expectations from the upstream tests.
The remaining answers are observations and do not contribute to the pass count.

| Suite | Pass | Wrong | Unknown | Timeout | Unsupported | Consistent without reference |
|---|---:|---:|---:|---:|---:|---:|
| Modularity | 1 | 0 | 0 | 1 | 7 | 0 |
| Misc | 6 | 0 | 0 | 0 | 52 | 17 |

miniTambis passed all 133 normalized goals. Galen timed out on 5,228 premise
axioms and 3,282 goals. In a separate compiled probe of the same normalized input,
parsing and absorption took 22 ms, leaving 4,636 triggers and zero residual GCIs.
The direct proof path covered 2,558 goals in 40 ms. Building the search context
for each of the first four remaining goals took about 100 ms. Their individual
tableau runs took 5.50, 8.44, 22.04 and 2.07 seconds. Search dominated the time
even with absorption. These four proofs do not establish the rest of the suite.

SUMO stops in translation with 28 datatype property declarations in 3,688 triples.
MechanicalEngineering, SWEET, koala, sio, wine and OWL2Primer also declare datatype
properties. OWL2Primer additionally imports an unavailable ontology and uses role
chains, Self and keys. Treating these inputs as object-only would change the
reasoning task. These inputs remain in the Stage 4 reports.
Stage 5 will rerun them as each missing feature becomes available.

### Regression checks

The demo output and the counts for all 24,000 random cases were unchanged.
KRSS, DIG, Liebig and WebOnt reproduced the v0.10 totals. The compiled DL'98
run kept the 300-second cutoff with six workers. It retained every previous
completion and finished two more ontologies. `uml-2` matched 61/61 in 126,814 ms.
`fss-gcis` finished in 104,350 ms with a discrepancy about equivalent names
(see `tests/known-errata.md`). The raw comparison remains visible. A separate
`ERRATUM` diagnostic requires proofs for the aliases and a full second tree
comparison. No benchmark data is rewritten. The remaining timeouts are bike2,
bike4 through bike9 and embassi-3.

The diagnostic rerun verified 81/81 rows for ckb-gcis and 134/134 for fss-gcis
after expanding just the proved equivalences. Of 31 ontologies, 21 matched
exactly, two matched with documented errata, and eight timed out. This raises
the number of validated completions from 21 to 23, still below the target of 28.

## Stage 5, part 1 (v0.12.0) — the NN rule and the OWL 2 harness

### NN

When a named node i carries ≤n r.C and a blockable node satisfying C points at it, the
number of its r-neighbors has to be fixed before blocking can be trusted. `nnStep` guesses
that number with checked binary cuts (≤1 or ≥2, then ≤2 or ≥3, and so on), lets the
ordinary ≥ rule create that many pairwise distinct witnesses, and merges the remaining
neighbors into them, keeping the "distinct" alternative of each merge. The witnesses are
listed in `CG.roots` and are never blocked. `roots` has no semantics: `exec`, `run_sound`
and the certificates are untouched, and no name is added to the interpretation.

`geNodes` marks witnesses as roots only if a blockable predecessor exists. An earlier
draft omitted this test. Successors of any named node with matching ≥n and ≤n bounds then
became roots, their successors did too, and the search never ended. Pellet's
`misc/parents.owl`, which has no inverse role at all, went from under a second to a
timeout. `dalinntest` contains a reduced form that fails without the guard.

**Measured effect.** No suite gained a completion. On 750 random KBs built around a
nominal with ≤n r⁻.C, v0.11 and v0.12 gave the same answers (711 satisfiable, 39
unsatisfiable). We have no input yet that v0.12 decides and v0.11 does not.

### OWL 2 conformance tests

`scripts/stage5.sh` selects species DL and Direct Semantics from the 489 frozen cases:
350 Approved and 31 Extracredit reasoning tasks, plus 9 Proposed and 21 without a status,
reported separately. Each task goes through RDF/XML and, where present, functional
syntax. A wrong answer from either reader fails the run. The table in the README is for
15 seconds per test. Of the 157 unsupported Approved and Extracredit tasks, most involve
datatypes or data properties; role chains, Self, keys and disjoint, reflexive,
irreflexive and asymmetric roles account for most of the others. Six unknowns exceed the
cardinality budget of 255. The seventh, `owl2-rl-invalid-leftside-maxcard`, ends in a
candidate model that fails the check. The 11 timeouts are all WebOnt description-logic
cases.

### Regression checks

The demo and all 24,000 random counts are unchanged, as are the Stage 1, 3 and 4 outcomes
row by row. The 20 audited theorems use only the standard axioms.
DL'98 is unchanged for all 31 ontologies
(21 exact, two documented errata, eight timeouts at 300 seconds).

## Stage 5, part 2 (v0.13.0) — role chains

A chain r₁ ∘ … ∘ rₙ ⊑ t says that every r₁…rₙ path from x to y gives t(x, y).

**Edges instead of automata.** SROIQ reasoners usually compile the chains into automata and
expand ∀t.C through their states. Those states need names of their own, and a proof that
adding them preserves the KB's consequences. We add the implied *edge* instead: `Act.chain` names the
path, `exec` checks each step and the axiom, and `addEdge_inv` and `path_sound` are the
only new parts of the soundness proof. All other rules then see an ordinary edge. When the KB has
chains, a transitive role t counts as t ∘ t ⊑ t, because its implied edges may lie on a
longer path. KBs without chains take the old route, so their behavior is unchanged.

**Blocking.** An implied edge can reach a distant node, whose ∀ then constrains the
descendants of its endpoint. Comparing the labels of a node, its parent and the edge between them
misses that. `View.links` collects (direction, role, ∀s.C) for the edges to all nodes that are not
descendants, and a blocker must have the same set. In 1,500 random cases with a chain of three
roles this lowered the unknowns from 9 to 2. Partial progress along a chain of three
or more roles is not recorded, so a bad fold is still possible; the model check
rejects it and the answer is "unknown".

**Models.** `transStep` also closes the candidate model under the chains, and
`Graph.check` checks them for every node (`chainFrom_sound`), in both the direct and the
indexed checker.

**Not checked.** OWL 2 DL requires regular chains and simple roles in number
restrictions. We do not check either. Certificates remain valid, but such inputs may run out of fuel.

**Tests.** `dalichaintest` compares Trans(r) with r ∘ r ⊑ r, and a chain of three roles with
two chains through a new role. Each random KB contains an axiom that forces an infinite path. Over
3,000 cases there was no disagreement. All eleven newly supported OWL 2 tasks passed.

### Regression checks

The demo, all 24,000 random counts and the Stage 1 and 3 outcomes are unchanged. DL'98 is
unchanged for all 31 ontologies. The audited theorems use only the standard axioms.

## Stage 5, part 3 (v0.14.0) — Self and role axioms

Only two notions are new to the kernel. `Concept.self r` holds of x when r(x, x).
`RBox.disj` lists pairs of roles that never relate the same pair of elements. The rest
reduces to them:

| Axiom | Encoding |
|---|---|
| Reflexive(r) | ⊤ ⊑ ∃r.Self |
| Irreflexive(r) | ⊤ ⊑ ¬∃r.Self |
| Asymmetric(r) | r and r⁻ are disjoint |
| Top property u | u symmetric and transitive, ⊤ ⊑ ∃u.{o} for a name o that no IRI can equal |
| Bottom property b | ⊤ ⊑ ∀b.⊥ |

The top property needs no extra semantics: u(x, o) and u(y, o) give u(o, y) by symmetry and
u(x, y) by transitivity. Conversely, any model of the other axioms can interpret u as the full
relation and o as any element.

The engine gets three actions: `selfEdge` adds a loop where ∃r.Self holds, `clashSelf` closes a
node with ¬∃r.Self and a loop, and `clashDisj` closes a graph where two disjoint roles join the
same nodes.

**Unraveling.** Folding a blocked node into its blocker can produce a cycle of one or two nodes,
which irreflexive and asymmetric roles forbid. `toGraphUnroll` makes m ≥ 3 copies of the live
nodes and leads each blocked node into a later copy, cyclically; siblings blocked by the same
node go to different copies. The model check decides whether the result is accepted. On the
random SHOIQ group it accepted no further case and made that group four times slower,
so it runs only for KBs with Self or disjoint roles, and never above 300 nodes.

**Tests.** `daliroletest` compares Reflexive(r) with the empty chain, both orders of a
disjointness axiom, and Asymmetric(r) with and without irreflexivity. 2,700 cases gave no
disagreement. The unknowns (up to 2% in the asymmetric group) occur in KBs that combine an
endless path with ≤1 restrictions.

### Regression checks

The demo, all 24,000 random counts and the Stage 1 and 3 outcomes are unchanged. DL'98 is
unchanged for all 31 ontologies. The audited theorems use only the standard axioms.

## Stage 5, part 4 (v0.15.0) — data values

**Semantics.** Data values are elements of the domain. An interpretation has a partial map `val`
from elements to values, and different elements must have different values (`ValOK`). So one value
is one element, like a nominal, and `data a` holds of x if x has a value in the range a. Only the
values that occur need to be in the domain. Data properties are ordinary roles, and number
restrictions, role inclusions and disjointness need nothing new.

A `Value` is a rational number, an element of a discretely ordered sort, or a text with a language
tag. Booleans and floats are such sorts; a float is its position in the order of all floats, so
-0 and 0 are different values, next to each other. `DAtom` has the basic ranges (all, rational,
decimal, integer, bounds, sort, text, untagged text, one value). All other ranges are ordinary
concepts over them: xsd:byte is integer ⊓ ≥ -128 ⊓ ≤ 127.

**Engine.** Two actions are new. `clashData` closes a node whose data literals contradict each
other: `refute` checks numbers, texts and sorts separately, enumerating integer intervals of up to
4,097 values, and `refute_sound` proves that no value satisfies a set it rejects. `valMerge`
merges two nodes with the same value. For completeness the finder splits a node on its possible values
when it has at least as many recorded distinct data nodes as values.

**Models.** `CG.values` assigns a value to every data node, most constrained nodes first, avoiding
the values of distinct nodes. Nodes with the same value are then joined. The model checker verifies
the values and that no two nodes share one, so this code needs no proof.

**Separating objects and data.** OWL keeps individuals and data values in separate domains. For a
KB that uses data, `datatypes.separate` adds a range for every role and makes every individual an
object. An axiom C ⊑ D that would constrain data values is restricted to objects. Goals are always
restricted, because a class may hold at a data value in a model; without this a data value could
be a false counterexample. If a goal is about roles, every role also gets a domain. KBs without data are
passed on unchanged.

**Datatypes at the initial release of this feature.** Supported: rdfs:Literal, rdf:PlainLiteral, owl:real, owl:rational, xsd:decimal,
the integer types, xsd:string, xsd:boolean, xsd:float and xsd:double, with the four order facets.
Irrational numbers have no literals, so owl:real adds them as a sort without an order, and facets
on owl:real are rejected. Other datatypes and facets, user-defined datatypes and
owl:topDataProperty are reported as unsupported. An ill-typed literal is also reported.

**Tests.** `dalidatatest` checks both kinds of certificate, forged steps and model checks. Random
sets of literals must be refuted or have a value: all 9,000 were decided. Random KBs over the
integers 0, 1, 2 agree with the same KBs over three distinct individuals in 2,700 cases, with no
unknowns. `tests/test_datatypes.py` covers the readers, separation included.

## Stage 5, part 5 (v0.16.0) — keys

HasKey(C, r, d) says that two named individuals in C are equal if they share a value for the object
property r and one for the data property d. The shared object must be named too; any data value will
do. This is a finite set of concept inclusions. With an atom N that holds of all named
individuals, there is one for each pair a, b:

    {a} ⊓ C ⊓ ∃r.(N ⊓ ∃r⁻.({b} ⊓ C)) ⊓ ∃d.∃d⁻.({b} ⊓ C) ⊑ {b}

The translation is exact. N only occurs on the left, so the inclusions {a} ⊑ N suffice: from any
model we get another by shrinking N to the named individuals. A data value is one element of the
domain, so ∃d.∃d⁻ expresses a shared value. The number of inclusions is quadratic in the number of
names. Anonymous individuals are not named, and names that occur only in the conclusion count, since
they belong to the vocabulary of the task. The reader rejects keys in conclusions.

## Stage 5, part 6 (v0.17.0) — dates, XML literals and the rest of the test syntax

**Dates with times.** A value is an instant, a rational number of seconds, with a time zone or
without one. The same instant in two zones is two values that compare as equal, as in OWL. New
ranges are all times, times with a zone, and bounds on the instant. If only one side of a
comparison has a zone, the other could lie up to 14 hours either way, so the bound moves by 14
hours. `refute` treats times like other numbers, and checks all zones when a single instant is
left.

A zone has a type of its own. With `Option Int` the compiler no longer borrowed the arguments
when it compared concepts, which made unrelated inputs about 35% slower.

**XML literals** are equal if their canonical forms are. The form is encoded as one integer in a
sort without an order. **String patterns** without repetition or character classes denote finite
sets of strings and are expanded, up to 256 strings; other patterns are unsupported.

**OWL 2 reading.** In OWL 2 annotations and axioms about annotation properties have no
semantics, so the OWL 2 runner ignores them, also in conclusions. The OWL 1 runners still reject
annotations in conclusions, because OWL 1 gives them a meaning. A class expression outside any axiom asserts
nothing, but it must be readable. An anonymous individual in a conclusion that nothing else
mentions says that some object belongs to a class, expressed with the top property. Imported
documents may import other documents of the test collection.

## Search order (v0.18.0)

Three changes to the rule finder, which needs no proof, and one small new proof step.

1. **Known disjunctions.** Disjunctions are nested: a ⊔ (b ⊔ c). The finder used to split unless
   a or (b ⊔ c) itself was in the label, even if c was. Now it evaluates the disjunction from the
   label.
2. **False sides first.** A disjunction with a side that contradicts the label leaves no real
   choice, so it is split before the others.
3. **Easy sides first.** A definition such as A ≡ ∀r.B adds A ⊔ ∃r.¬B to every node. Trying the
   existential first creates successors that need successors of their own. The new step `brR` tries the
   right side first when only the left side asks for successors.

The order of the sides decides which graph the search finds, and a few finished graphs cannot be
folded into a model. In that case `isSatI` searches once more in the plain order. Because of this no
random case went from an answer to unknown; two went from unknown to a checked model.

`WebOnt-description-logic-631` went from 14 seconds to 0.03, and 634 from a timeout to 0.03.

## A finder with memory (v0.19.0)

Sampling `bike5` showed two thirds of the time in comparing concepts: at every step the finder
scanned the labels of all nodes again, though a step usually touches one node.

`FState` marks, for four scans (clashes, data clashes, non-branching rules, disjunctions), the
nodes where the scan found nothing. After an action the marks are removed from the nodes it
touched, from nodes that blocking added or removed, and for the first and third scan also from
their neighbors. Merges and unknown actions remove all marks. Scans go through the nodes in the
same order as before and skip only marked ones, so the finder returns the same action. The equal
random counts, and equal numbers of tests on the DL'98 ontologies that finished before, confirm this.

A wrong mark could only make the search miss a rule, which ends in a model that fails its check
or a longer search. The proofs do not depend on it: refutations are checked by `Refutation.check`
and models by `Graph.check`, as before.

The kernel reduces array updates slowly, and the example theorems in `Dali/ABox.lean` and `Dali/Kin.lean` did not finish. They use `memo := false`.

After this change no single function dominates. `embassi-3` (solved in v0.20), Galen, wine and the remaining OWL 2 timeouts need
other work: views updated step by step, faster `neq` lookups for large cardinalities, and better
handling of large enumerations.

## Definitions among the inclusions (v0.20.0)

OWL has no separate syntax for definitions in this pipeline: A ≡ C arrived as A ⊑ C and C ⊑ A. The
second inclusion became a choice at every node. In `WebOnt-description-logic-201`, with 66 acyclic
definitions, a graph of 75 nodes had 1,500 open choices.

The reasoner has handled definitions lazily since v0.2: C is added only where A is in a label, ¬C
only where ¬A is, and `fixDefs` computes the extension of A in the finished model. `KB.define` makes
the inclusions available to it. A pair is accepted if

- C ⊑ A is an inclusion and every conjunct of C follows from A by an inclusion A ⊑ D (so the right
  side may be split over several axioms);
- A has no other definition;
- the definition closes no cycle with those chosen before. `fixDefs` would not settle on a cycle.

Only the first condition matters for correctness, and `KB.define` checks it again after the unproved
choice. `KB.define_models` states that the old and the new knowledge base have the same models.

The search can end in a different graph. In random tests a few cases changed from an answer to
unknown and more changed the other way, so the front end asks the original knowledge base if the
rewritten one gives unknown. `dalidefinetest` compares the two forms and requires equal answers.

**Shared tables.** For SWEET, with 1,619 goals, nearly all the time went into absorbing the same
TBox again for every goal. `KB.prep` keeps the result together with the proof that it is sound.

Left: Galen, where the proof checker scans the whole TBox at each lazy unfolding; wine; and
cardinalities of 128 and more.

## Indexes (v0.21.0)

**The TBox in the checker.** A step `lazy a` is valid if the TBox has an axiom a ⊑ c. The checker
used to scan all axioms at each step. `TB.tab` holds them in buckets by a hash of the trigger, and
`TB.Sound` also covers the buckets: `mem_buckets` shows that every entry comes from the list. Proofs
in the kernel leave the index empty and scan the list, as before.

**Different individuals.** The wine ontology with its imports has 33,662 inclusions
{a} ⊑ ¬{b} between 53 individuals (832 different pairs). Copying them into labels made
every label long. They matter only when a node carries both a and b, so the finder keeps the pairs in
a table and adds ¬{b} at that moment, which gives the clash. Disjunctions of nominals also ask the
table, so an excluded side still counts as false. Below 500 pairs the copies are cheaper.

Hashes are reduced as machine words (`slot`): `hash.toNat` is often a big number, and dividing it
cost more than the scan it replaced.

Left: in wine, Galen and `WebOnt-description-logic-661` the view of the graph is rebuilt from all
facts at each step. It should be updated instead.

## Cheaper steps (v0.22.0)

**The view.** Labels, neighbors, parents and blocking were computed from all facts and edges at each
step. Every action except a merge only puts new facts and edges in front of the lists, so
`FState.refresh` appends those to the old view. Blocking of a node depends on its ancestors, so it
is computed again only below the nodes touched. With role chains, or when the first ≤ appears, it is
computed again everywhere. `dalijumptest` compares the result with `CG.view` at every step.

**Late rebuilding.** When a branch turns out not to matter, its split is dropped from the proof,
and the proof must be rebuilt because node numbers and justifications can change. This happened at every
skipped branch; in wine a jump skips about 800. Each step of a proof already records the numbering it
was made in, so one rebuild at the root does the same. The rebuilt proof is checked in full, as before.

What is left in wine is the search itself: a conflict jumps back over hundreds of branches that
have nothing to do with it, and they are all tried again. The next version should first
split where the last conflict was.

## Conflicts first (v0.23.0)

Backjumping skips branches that do not matter for a conflict, but the search then tried the same
unrelated disjunctions again before it came back to the ones that do. In a refutation only the
splits that matter are left. `Refutation.splits` collects a few of them and `FState.note` puts them at
the head of a list that the finder asks first, after disjunctions with a false side.

In wine nearly all conflicts came from ∃madeFromGrape.{o} at a node with a ∀ that excludes o. The
existential was applied last, after 1,000 disjunctions, although its successor is an existing node.
Now it goes before the open disjunctions. This starts only after a conflict: in SWEET, where
most goals need no search, applying all of them first made the whole test seven times slower.

The average jump in wine fell from 800 branches to 160, but the search still does not end within a
minute. Its conflicts repeat with other choices in between, which calls for learning: keeping the
reason of a conflict as a new axiom for the nominal, checked like any other step.

## Learning from conflicts (v0.24.0)

**Analysis.** `searchLearn` walks back from a closed branch and keeps the set of facts, edges and
inequalities that its refutation used. A step that made none of them is dropped. If a split made none
of them, the second branch is not needed. This replaces the dependency labels: it is more precise and
costs little while the search moves forward. Steps can now be missing in front of a step that makes
nodes, so a `grow` step first leaves their numbers unused, and no node is ever renumbered.

**Learned conflicts.** What was used is a small graph, a `NoGood`. The search files it by the hash of
its parts and closes every later graph that contains it with the step `known k`. The refutation that
led to it is kept once, and later refutations refer to its number. At the end `TB.learn` replays the
refutations in order, each on its own small graph. `TB.Sound` says that no interpretation realizes a
learned conflict, and `TB.learn_sound` proves that this survives each addition. A conflict whose
replay fails becomes `none`, and then every step that refers to it is rejected.

A step `known k` can move the nodes: if π realizes the graph, then i ↦ π(to i) would realize the
conflict. The search uses this for conflicts about one node, which hold at every node, like a new
concept inclusion.

**What the traces showed.** Learning alone did not solve wine. Its conflicts were few and small, but
each was found about 1,000 steps after the choice that caused it. The other changes find conflicts
earlier or avoid work that has nothing to do with the question:

- {∃r.C, ∀r.¬C} was a conflict only after the successor existed. `clash` now accepts C with the
  negation normal form of ¬C.
- An absorbed domain axiom ∃r.⊤ ⊑ D waited for the successor, in 661 about 4,500 steps. `Why.domE`
  needs only ∃r.C or ≥n r.C in the label.
- At a node with ≤1 r, one side of a merge closes at once, so it is not a choice and goes first.
- ≥5 r.C with ≤3 r.C waited for the five successors. `clashNum` compares the numbers.
- A conflict from ≤n listed every inequality in both directions. Most were then too large to be kept.
- Wine has 175 goals and 206 individuals, and every goal expanded all individuals. Now they sleep
  (`FState.awake`) until an edge joins them to node 0. The finder answers `done` only after it woke
  all of them, so a model still covers the whole ABox.

**Blocking without inverse roles.** Nothing travels from a node to its predecessor then. Any
earlier node whose label contains the label of j blocks j (`Blocking.sub`). Siblings block each other
this way; in 661 most of the graph was siblings with nearly the same label. `FState.refresh` updates
the blockers step by step, and `dalijumptest` compares them with a computation from scratch.

The blocker can have a larger label. If the blocked node is kept as a copy of it (`toGraphCopy`),
the copy gets only the successors that its own label asks for. The first attempt copied all edges, and
the extra ones brought in domain axioms that the copy did not satisfy. The model checker rejected those
models, so 11 of the DL'98 hierarchies had undecided entries until this was fixed.

**Numbers.** `mkLeast` and `mkMost` write ≥1 r.C as ∃r.C and ≤0 r.C as ∀r.¬C, proved in
`nnfP_sem`. ≤0 no longer turns on pairwise blocking. The random test "∃/∀ vs. ≥1/≤0" now mainly
checks this translation, because both sides reach the tableau in the same form.

**Regression counts.** The older random counts are the same as in v0.23, with one exception:
`dalidefinetest 300 20` has 11 unknowns with inclusions instead of 10. In that case the steps come in
another order and the model has 111 nodes instead of 49. It is found with fuel 6,000, but not with the
3,000 of the test.

**A test with a wrong expectation.** The WebOnt test `miscellaneous/Manifest010` had always timed out.
Its answer is now "false" with a checked countermodel, but the test expects an entailment. A second
model, of the premises with an empty hasDrink role, confirms the answer without the encoding of the
conclusions. See `tests/known-errata.md`.

**Still open.** `WebOnt-description-logic-662` to 664 repeat conflicts between ∃R.C and ∀R.¬D, where
C and D exclude each other only by further axioms. `I5.8-003` to 005 need 128 different data values.
Cardinalities above 255 are answered with unknown.

## All OWL 2 syntaxes (v0.25.0)

**Readers.** The OWL 2 documents define five syntaxes. RDF/XML and functional syntax were read
before; now Turtle (with N-Triples), OWL/XML and Manchester syntax are read as well, in Python like
the others and without new trusted code: each reader produces the input of an existing translation.

- `scripts/turtle.py` reads Turtle 1.1 into the same triples as `rdfxml.read`, so the RDF mapping
  of `owl.py` applies unchanged. The names follow the Turtle grammar exactly (PN_PREFIX,
  PN_LOCAL, blank node labels), escapes are checked, and `ntriples=True` accepts only N-Triples.
  Its printer writes N-Triples. IRIs are now resolved by RFC 3986, section 5.2, instead of
  `urljoin`, in all RDF readers.
- `scripts/owlxml.py` and `scripts/manchester.py` read into the parse tree of `functional.parse`,
  and their printers write that tree back. Both also take the OWL API's habits: under an xml:base
  that ends in `#`, `IRI="Thing"` is appended to the base (RFC 3986 would drop the last segment),
  and Manchester frames may start with a class expression (a general inclusion) or an inverse
  property. The Manchester reader needs the kinds of properties for `p some X`; it takes them from
  the frames, and from the filler if a property is not declared.
- `scripts/syntax.py` recognizes the syntax of a document from its content, so `stage3.py` and
  `stage4.py` read any of them, including Turtle in a file named `.owl`.

**Changes to the translations.** The functional-syntax path now has what the RDF path had:
imports (`functional.merge`, which also scopes blank nodes to their document), anonymous
individuals (in premises they are Skolem constants; in a conclusion an unshared tree of them becomes a
concept, as in `owl.py`), and annotation axioms, which have no meaning in the Direct Semantics. An
axiom with one class (`EquivalentClasses(C)`) is true; the OWL API writes such axioms. The RDF path
now accepts annotations of annotations, axioms about an anonymous inverse property
(`[owl:inverseOf p] rdfs:domain C`), and a reified axiom without its main triple: Protégé gives the
annotated copy its own blank nodes, and an annotated axiom is still an axiom.

**Ontology headers in conclusions.** In OWL 2 an `owl:Ontology` triple in a conclusion claims
nothing; `stage4.py` reads modern ontologies the same way. In the OWL 1 tests it does claim something:
WebOnt `Ontology/Manifest003` expects that a conclusion with a header is not entailed by premises
without one. That claim becomes the goal ⊤ ⊑ ⊥, which only an inconsistent KB entails. A first version
dropped the header everywhere, and this test answered "wrong"; that is how the rule was found.

**Tests of the readers.**

| Check | Result |
|---|---|
| W3C RDF 1.1 Turtle tests (`scripts/rdftests.py`) | 145 evaluation, 74 positive and 94 negative syntax tests pass |
| W3C RDF 1.1 N-Triples tests | 41 positive and 29 negative syntax tests pass |
| OWL API (4.5.29) renderings of the 423 OWL 2 test documents | OWL/XML: 380 parse trees equal to the OWL API's functional syntax, 17 differ only by a one-class intersection the OWL API writes in OWL/XML; Manchester: 386 equal, the other 11 lack axioms that the OWL API's Manchester writer drops |
| Our printers, all 423 documents | OWL/XML and Manchester round trips give the same tree |

`scripts/syntaxes.sh` downloads ROBOT's jar (for the OWL API; not vendored), renders every OWL 2
test document in Turtle, OWL/XML, Manchester and functional syntax, and `stage5.py --syntax` runs the
tests from any of them. `--syntax fs-owx` and `fs-omn` take the W3C's own functional syntax through
our printers instead.

| OWL 2 syntax (15 s per task) | Approved (350) | Extracredit (31) | Proposed (9) | No status (21) |
|---|---:|---:|---:|---:|
| RDF/XML (the W3C documents) | 350 | 15 | 9 | 20 |
| Turtle (OWL API) | 350 | 15 | 9 | 17 |
| OWL/XML (OWL API) | 350 | 15 | 9 | 19 |
| Manchester (OWL API) | 350 | 15 | 9 | 19 |
| Functional (OWL API) | 350 | 15 | 9 | 19 |
| W3C functional syntax through our OWL/XML or Manchester printer | 78 of the 78 that have it | – | 5 of 5 | 19 |

No syntax gives a wrong answer; the Extracredit misses are the same eight unknowns and eight
timeouts in every syntax. Unsupported rows are inputs that are not OWL 2 DL (one property both a
data and an object property, two tasks) or that the OWL API cannot read (two documents). In a first
run of all syntaxes at once, wine (`WebOnt-miscellaneous-001`, 002, about 11 s alone) timed out in
some of them.

**Results elsewhere.** WebOnt: 175 pass (from 162). The 20 tests with datatypes in their manifest were
skipped before; now only the two that assume an unsupported datatype are. Modularity is unchanged.
Misc: `ticket539.ofn` (checked inconsistency), `float_intervals.ttl` and `jena-datatypes.owl` (checked
models) are now read. The Lean code is unchanged, so are the random counts, the demo and the axiom
audits.

## The rest of the OWL 2 datatype map (v0.26.0)

**Patterns in Lean.** `Dali/Regex.lean` has regular expressions over code points: classes of
code point ranges, sequence, choice, intersection, bounded repetition and (inside the checker only)
complement. A text matches when the Brzozowski derivative by each character ends in a nullable
expression, and that is the definition of matching (`Re.accepts`), so there is nothing else to trust.
The atom `pat onLang src` holds for a text whose characters, or language tag, match the expression
`src`. `src` is kept in a small prefix notation and parsed when needed: with a field of type `Re`,
`DAtom` made the comparison of concepts, the hottest function of the engine, 45% slower on wine.

**Refutation.** `refute` now puts all patterns on the characters of a value into one expression,
with the negative ones complemented, and the same for the language tag (`textRe`). `Re.isEmpty`
shows that such an expression matches nothing by finding a list of expressions that contains it,
has no nullable member and is closed under derivatives. Closure has to hold for every character,
but the derivative of an expression depends on the character only through the ranges in it, so one
character per piece of the partition they make is enough (`rep_exists`, `deriv_congr`,
`closed_sound`). A text that `plain` keeps untagged and a negative literal excludes is put into the
character expression as well. Without `plain` a negative text value stays out of the expression,
since it excludes a pair of characters and tag; such sets can end in "unknown".

**Models.** `candidates` takes strings from a breadth-first walk over the derivatives of the
positive patterns (`Re.samples`, unproved), and tags from those of the language patterns. The
model checker tests them like any other value.

**Readers.** `scripts/xsdregex.py` translates XSD regular expressions (escapes, Unicode categories
from Python's tables, a few named blocks, class subtraction) into the same expressions, and
matches with the same derivatives to check literals. `scripts/datatypes.py` then has:

- the string types normalizedString, token, language, Name, NCName and NMTOKEN as `plain` with the
  pattern of their value space; their literals are whitespace-normalized and checked;
- xsd:length, minLength and maxLength on strings as patterns, xsd:pattern, and rdf:langRange
  (basic filtering, RFC 4647) as a pattern on the lower-case tag;
- xsd:hexBinary and xsd:base64Binary as two sorts of octet sequences, numbered by length and then in
  order, so their length facets are bounds; xsd:anyURI as a third sort;
- datatype definitions, in both readers (`DatatypeDefinition`, and `owl:equivalentClass` between a
  datatype and a data range). OWL 2 DL requires them to be acyclic; the readers substitute them. A
  restriction of a restriction, not OWL 2 DL but common, applies the facets to the built-in at its root.

**Counting without successors.** ≥n p.D asks for n distinct values. Before, the search made n
successors and looked for values for them; 20 values for 19 integers already took minutes.
`clashFew` closes a node with ≥n r.C and ∀r.D₁, …, ∀r.Dₖ when C and the Dᵢ are data literals that
fewer than n values satisfy. `allValues` lists all values of a set of literals when they are
integers or elements of a sort between two bounds, keeping those that satisfy all the literals (so
∀p.¬{5} counts too, as in WebOnt I5.8-004); `allValues_mem` proves the list complete, and the
proof of `clashFew` is the pigeonhole principle over the injective `val` of `ValOK`. Since no
successors are needed, a KB with a cardinality above 255 is now searched once without expanding
large numbers (`geMax` 16); if that does not refute it, the answer is still "unknown".
`greedyNeq` keeps the inequalities in a hash set and stops once it has enough nodes: with ≥127 it
had been the whole run time. The kernel cannot reduce hash sets, so the search without memo tables,
which kernel proofs run, still looks the inequalities up in the list. The set is built outside that
branch: built inside it, the compiled code rebuilt it for every lookup.

**Standalone expressions.** An OWL 1 document may contain a class expression outside any axiom.
Its abstract syntax is EquivalentClasses(C) with one class, which every interpretation satisfies
(WebOnt I5.26-010, I5.5-005). The reader now reads it and asserts nothing in OWL 1 too, as it already
did for OWL 2.

**Found on the way.** `refute` did not see that a time can be neither in `time` nor `zoned`
(seed 3 of `dalidatatest`). `numVals` took the first bounds instead of the tightest ones.

**At v0.26.** owl:topDataProperty relates every individual to every data value, and a model of Dali
has only the data values it needs. Quantifiers over it are statements about whole data ranges,
which need their own proofs; it stays unsupported. So do datatypes outside the OWL 2 datatype map,
such as xsd:duration and XSD files.

## Large numbers: models from the quick search (v0.27.0)

**Models.** Since v0.26.0 a KB with a number above 255 gets one search that leaves such numbers
unexpanded (`geMax` 16). Only a refutation was used. A model from that search is as good as any
other: `isSatI` returns `.sat` only with a proof that the graph passed `Graph.check`, and a graph
that leaves an at-least restriction unsatisfied fails the check, so nothing is assumed about the
numbers that were skipped. WebOnt 909 gets a model this way.

**Data successors.** ≥n r.C with ∀r.D for a data range D asks for n data values. They are leaves:
no rule applies to them except the data rules, so building them is cheap compared to object
successors, where n(n-1)/2 inequalities meet merges and blocking. The limit for them is 4,097,
the number of values `refute` enumerates. WebOnt I5.8-002 (256 bytes) needs 256.

**greedyNeq.** With 256 successors the graph has 32,640 inequalities, and every call put all of them
into a fresh hash set, growing it step by step. It now takes only the pairs among the nodes it
looks at, each pair once with the smaller node first, in a table sized up front.

**909.** The expected answer is wrong; see `tests/known-errata.md`. The runners report "erratum"
only after a second checked model of the premises plus "nothing has an f-K-to-1 successor".

**Not done.** 903, 904, 906, 907 and 910 need hundreds to 60,000 elements. They point to an
algebraic treatment of number restrictions; see the roadmap.

## Real ontologies: ORE 2015 and the ABox split (v0.28.0)

**Benchmark.** The ORE 2015 reasoner competition corpus (Zenodo 18578, CC BY-NC-ND, fetched by
`scripts/fetch-ore2015.sh`, never vendored) has 1,920 ontologies in functional syntax.
`scripts/ore.py` reads one, names every declared or used class, and asks `daliowl` to classify
(`{"premises": …, "classify": [names]}`). The answer lists `sub A B` for every proved subsumption
between different names (also indirect and equivalent ones), `unsat A`, and `unknown` for what
was left undecided, or just `inconsistent`. `scripts/Reference.java` prints the same lines from
HermiT or ELK through the OWL API in ROBOT's jar. The reference is another reasoner, not ground
truth; a difference is a lead to investigate, not a verdict.

**What the first baseline showed.** No answer differed from the references. The time went to three
places: knowledge bases with hundreds of assertions, where every satisfiability and subsumption
test expanded the whole ABox again; TBoxes with nominals (hasValue on classes), which have the
same cost and no easy way out; and single hard tests in SRIF and SHOIN(D) ontologies.

**The split.** Without nominals and data ranges in the TBox and the definitions, the assertions of
a consistent knowledge base do not change the subsumptions between names. `Dali/Split.lean`
proves it: the disjoint union of a model I of K and a model J of the TBox is a model of K
(`models_dsum`). Concepts keep their meaning on I's side and, if local (no nominal, no data range),
on J's side; both facts are one lemma about embeddings whose image is closed under role
successors (`sem_emb`), with the lists of the number restrictions mapped along the embedding.
Nominals are interpreted on I's side, and J's elements carry no data value, so that different
elements still stand for different values. Hence:

- `KB.not_sub_of_split`: if K is consistent, a counter-model of c ⊑ d in the TBox refutes it in K;
- `KB.sat_of_split`: a local concept satisfiable in the TBox is satisfiable in K;
- `KB.sub_of_gcis`: what the TBox proves, K proves.

`classify` checks the condition (`KB.splitOKB`, proved to imply it), runs one consistency check of
K, and classifies the names against `K.tboxPart`. ore_ont_11316 (1,821 classes, 11 assertions)
takes 15 s instead of 48 s, ore_ont_11577 (268 classes, 1,111 assertions) 1.2 s instead of a
timeout.

**Tried and dropped.** The first version did not prove the split: it joined the TBox's models to the
model of K and let `Graph.check` accept the union. It was sound, and it also covered some TBoxes
with nominals by identifying the nodes of a nominal, but the check of a union of a thousand
models was slower than classifying with the ABox (11316 went from 48 s to over 300 s), and with
topObjectProperty, which every node reaches, the union needed a transitive closure and still
failed. A proof costs nothing at run time.

**Not done.** TBoxes with nominals or data ranges classify with the ABox as before. ore_ont_13762
(11 classes, 382 assertions, hasValue on classes) needs 12 s per test. Starting each test from the
checked model of K is the next candidate for these (roadmap 1.5, item 2b).

## Fewer tests and cheaper checks (v0.29.0)

Profiles of the slow ORE ontologies without assertions (ore_ont_2129: 5,879 classes, 6,266
axioms, all of the form A ≡ B ⊓ ∃r.C) showed two costs: one subsumption test per pair that the
models did not refute, and the model check of every satisfiability test against the whole
ontology.

**Traversal.** `classifyCore` takes the rows of the hierarchy in order of their number of
candidate superclasses (few first: high in the hierarchy), and in a row the candidates with the
most candidates first (the most specific). Proving a ⊑ b adds every known superclass of b to a:
K ⊨ a ⊑ b and K ⊨ b ⊑ c give K ⊨ a ⊑ c, so they need no test. ore_ont_11316 needs 75 subsumption
tests instead of 8,576. This is the part of enhanced traversal that keeps every answer certified;
the refutations still come from models.

**Relevant axioms.** `Graph.check` skips an inclusion whose left side holds at no node, and a
definition whose two sides hold at no node: `mayHold` is false only for a name that no node has,
and for conjunctions, disjunctions and existentials that need one (`holds_of_mayHold`). The
checker is the same function as before on what it returns (`referenceCheck_relevant`), so
`check_sound` is unchanged. A three-node model of a 6,000-axiom ontology meets a few dozen of them.
`fixDefs`, on the search side, skips such definitions too.

**Neighbors.** The indexed checker computed ∃r.C and ∀r.C at a node by looking at every node of
the graph. It now looks only at the node's neighbors in the adjacency table (`nbrs`, `mem_nbrs`),
which contain every related node: quadratic becomes linear in the edges. `extensionB_eq` is proved
for the new form.

ore_ont_2129: 27 s instead of 130 s; ore_ont_11316: 6.5 s instead of 15 s (v0.28.0). On the ORE
tracks up to 10,000 axioms, the ontologies both versions classify take 1,059 s instead of 3,015 s
(EL) and 2,270 s instead of 3,157 s (DL); 150 and 112 are classified (147 and 110).

## A disjunct is enough for ∃ (v0.35.0)

The ∃ rule creates an r-successor for ∃r.C unless an r-neighbor already has C. "Has C" meant C in
the label, literally. For ∃r.(A ⊔ B) next to a neighbor labeled A this is too strict: with inverse
roles the existential often points back to the parent, which has A but not the disjunction, so the
rule built a new node, that node asked for its own parent-like successor, and the tree grew until
blocking caught up. In a 39-axiom core of ore_ont_541 (biotoplite: role inclusions, inverses, a
functional role) the graph reached 1,933 nodes.

The rule now accepts a neighbor where C is true by the propositional rules alone (`trueIn`: an atom
in the label, one true disjunct, both true conjuncts, a weaker number restriction), and any
neighbor for ∃r.⊤. This is search code: a "satisfiable" answer is still a model that
`Graph.check` accepts, and the model of a complete clash-free graph makes C true at that neighbor.
The core needs 12 nodes (0.12 s instead of 6.6 s); the satisfiability of biotoplite#Action, a timeout
before, takes 0.13 s.

**Readers.** OWL ontologies often declare r ⊑ owl:topObjectProperty. The universal role relates
every pair of individuals, so the axiom holds in every interpretation, but the readers translated
it, and the top property brought its anchor nominal (⊤ ⊑ ∃U.{anchor}) and transitivity into every
test. `drop_trivial_top` drops such inclusions and chains, and the inverse declaration of the top
property when nothing else mentions it. Adding a tautology back gives the same models, so the
answers about the remaining names are the same (ore_ont_13762: 180 s to 54 s, the same hierarchy).

## Pre-model reuse and nominal assertions (v0.38.0)

When the TBox has nominals (hasValue in class axioms), v0.28.0 cannot set the ABox aside, and every
test expands the whole ABox again. ore_ont_2453 (415 individuals, 38,475 premises, most of them the
n² pairs of `DifferentIndividuals`) spent about 2 s per test and timed out.

**Pre-model reuse.** `KB.premodel` keeps the final graph of the consistency check. `isSatFrom`
shifts it by one node (`CG.shift`) and puts the tested concept and the GCIs at the new node 0.
Search from there is search like any other: if it finds a complete clash-free graph, its model must
pass `Graph.check`, and only then does `classifyCore` take the answer. A clash proves nothing, since
the pre-model holds choices that a search from scratch need not make, so the test is run again from
scratch, as before. Subsumption tests C ⊑ D use the satisfiability of C ⊓ ¬D (`KB.sub_iff`). The path
is taken only when the TBox has at least 16 nominals and the ABox cannot be set aside.

**∃r.{o} as an edge.** The ∃ rule built a new r-successor with {o} and the merge rule then merged it
with the node of o, which rebuilds the view of the search. `Act.nomLink i r j o` adds the edge i r j
directly when j has {o}. Its soundness is one line of `NomOK`: o denotes a single element, so the
r-successor of i in {o} is the element of j.

**Assertions in the checker.** `{a} ⊑ C` holds when C holds at the node of a, the only node where {a}
holds. `gciAtL` evaluates C there only, with ∃r.{b} as one edge test and ¬{b} as one comparison
(`holdsAtL`), and `checkGCIs_split` proves that splitting the GCIs this way gives the same result.
The node of a nominal comes from a list in the kernel version (`assertsRef`) and from a hash map in
compiled code (`assertsFast`); `@[csimp] assertsRef_eq_assertsFast` proves them equal, so the kernel
never reaches `Std.HashMap`.

## Different individuals as binary digits (v0.41.0)

`DifferentIndividuals(a1 … an)` was read as n(n−1)/2 axioms {ai} ⊑ ¬{aj}. In ore_ont_1481 (1,063
individuals) these were 266,085 of 267,925 premises, and every node of an individual carried more than a
thousand negated nominals; without them the ontology classifies in 101 s, with them it timed out at 600 s.

For 16 members or more the readers now give member i the binary digits of i on ⌈log₂ n⌉ fresh names:
{ai} ⊑ Bj if digit j of i is 1 and {ai} ⊑ ¬Bj if it is 0. Two members denoting the same element would
need a digit both ways, so they are different in every model. Conversely, a model of the rest in which
the members are different becomes a model of the new axioms by reading Bj as the set of members whose
digit j is 1. The result is a conservative extension, as for `drop_trivial_top`: every answer about the
original names is the same. The fresh names contain spaces, so they cannot clash with an IRI, and the
ORE runner leaves them out of the classified names. Groups with fewer than 16 members, or with a repeated
member (which makes the KB inconsistent), keep the pairs. Nothing on the Lean side changes; the reasoner
sees ordinary assertions.

## Proofs from the TBox alone, and label sets in the checker (v0.42.0)

Pre-model reuse (v0.38.0) can only find models: a clash in a search that starts from the model of the
ABox proves nothing, and the test is rerun from scratch with every assertion. In classification most
tests are subsumptions that hold, so most tests paid twice. In ore_ont_1481, 802 of 951 tests.

Models are monotone in the axioms: every model of K is a model of K with fewer class axioms
(`KB.unsat_of_gcis`). When the pre-model is in use, `classifyCore` first tests the concept against
`{ K with gcis := K.tboxPart }`, the class axioms without the assertions. An unsatisfiable answer
there is unsatisfiable in K, with the lemma as the proof. A model there is dropped, since the
assertions may refute it through nominals, and the test goes on to the pre-model and then to a search
from scratch. In 1481 every test is now answered by the TBox (802) or the pre-model (149).

The checker's atom tables asked `List.contains` of every node's label, 16–19 % of the time in 1481.
`extensionW` takes a table of per-node sets and a membership test; the kernel uses the label lists,
compiled code a `Std.HashSet` per node built once per check, and `@[csimp] indexedCheck_eq_fast`
proves the two equal (`indexedCheckW_eq` holds for any membership test that agrees with
`List.contains`). As in v0.32.1 and v0.38.0, kernel `decide` never reaches the hash sets.

## Sparse candidate rows (v0.43.0)

A row of candidate superclasses is not tested, all names, or the names still possible, as a list and a byte
table (`CRow`). `refine` visits only the remaining entries of a row once refined; the entries cleared are
the same as before. See `note/implemented/2026-12-26-sparse-candidate-rows.md`.

## Assertions through the adjacency rows (v0.44.0)

v0.38.0 tests an assertion {a} ⊑ C only at the node of a, but evaluates C there with `holds`, whose ∃ and ∀
look at every node and, for each, at every edge of the graph (`roleB`). For a pre-model with many nodes and
an ABox of ∃-assertions this was 21 % of the time of ore_ont_960. `holdsRow` evaluates a concept at one node
through the adjacency rows that the indexed check builds anyway: ∃r.C and ∀r.C visit the row of the node,
and ∃r.{b} looks for the node of b in the row. `holdsRow_eq` proves `holdsRow g (adjacency R g) = holds R g`
by the same induction as `extensionW_eq`; the compiled `assertsFast` uses it, and the kernel keeps
`assertsRef` (`@[csimp]`).

## Axioms indexed by name (v0.45.0)

`Dali/Index.lean` groups the axioms once by a name their left side needs (`guardOf`); the check of a graph
reads the groups of the names that label its nodes. `checkIdx_sound` turns a positive answer of the
indexed check into one of `Graph.check`. See `note/implemented/2026-12-26-axioms-indexed-by-name.md`.

## Hash indexes for definitions (v0.46.0)

`KB.define` chooses definitions with a hash-indexed function outside the proofs (`implemented_by`); its two
filters are one function proved equal to an indexed one (`split_eq_fast`). See
`note/implemented/2026-12-26-hash-indexed-define.md`.

## Role checks over neighbors (v0.47.0)

Once assertions went through the rows, a profile of ore_ont_960 taken after start-up showed `related` at
55 %, called from two loops over all pairs or triples of nodes: `transStep`, which closes a graph under
transitive roles before it is checked, and the checker's test of inverse roles. Both now visit only the
nodes in the adjacency row of a node, which lists every node it is related to (`related_mem`). In the
checker this is `allNear`, already used for role inclusions; `allNear_eq_mem` and `related_adj_mem` keep
`indexedCheckW_eq`, so the kernel still sees the plain all-pairs test. `transStep` is search code and
unproved: it builds each node's list of neighbors once per step, sorted and without duplicates.

Two costs of building the rows then showed up and are now memoized in compiled code only: the closure of
each role on an edge under role inclusions (`upMemo`, a hash map from role to closure; `@[csimp]
adjacency_eq_fast`), and the value of each node for data atoms (`valTable`; `@[csimp] valTable_eq_fast`).
ore_ont_960 alone fell from 4,150 s to 1,214 s with the same tests (the same server); it is still far from 300 s,
and the number of tests is the next cost.

## Group satisfiability tests (v0.48.0)

Classification first shows each name satisfiable or not; any name in the labels of a checked model
counts as satisfiable. On ore_ont_960 a model of one name showed few others, and each of the 2,078 tests
searched and checked a graph of hundreds of nodes. `satGroupFrom` gives k names k new nodes in one graph
(the pre-model shifted by k, or the graph of a test of ⊤) and searches once; `CModel.ofI?` checks the
result, so the answers rest on the checker as before, and a group that fails is split in two
(`groupModels`). Nothing new is proved.

The search on one graph with k roots can cost more than k small searches: every step scans all nodes,
and one unsatisfiable name makes the search backtrack over the other roots. On ontologies whose single
tests take a few milliseconds, groups of 32 made classification up to four times slower, and no count of
axioms, nominals or nodes per name separated them from those where groups win. So the classification loop
measures: it times every single test (a running mean) and every group, in compiled code only (`timed`
returns 0 in the kernel). A group of k names that settles names at under half the cost of single tests
doubles k, up to 32; otherwise k halves and the wait before the next group doubles. The choice of groups
depends on timing, so statistics can differ between runs; the hierarchy cannot.

Group graphs made a quadratic step visible in `transStep`: role chains looked up the ends of a path by
scanning all edges for each node. Chains now go through the adjacency rows, like transitive roles.

## One saturation model for EL knowledge bases (v0.49.0)

A classifier that searches one model per name pays for every name, and on EL knowledge bases one model
suffices: the canonical model, in which A ⊑ B holds only if it follows. `EL.model?` saturates the
knowledge base (unproved) and returns that graph; `classifyCore` gives it to the checker before the
satisfiability tests. If accepted it is a model like any other, so it removes candidates and shows names
satisfiable; only subsumptions that hold are left to test.

The graph has one node per name, so the check had to be local. `candNodes` computes from a left side the
nodes that can be in it (through label and edge indexes), and `checkLocal` tests an inclusion there only;
`checkLocal_sound` proves that this implies `Graph.check`. Adjacency rows are built in one pass, long rows
hashed, and role chains followed through successor tables, each with a proved equivalence.

## Sparse hierarchy (v0.50.0)

The hierarchy and the candidate rows were n × n tables; a large ontology has millions of times fewer
pairs that hold. A row of the hierarchy is now the set of proved superclasses, a partly refined
candidate row the ascending list of names still possible, and unsatisfiable names have no row
(`Hier.has`). The order of the tests is unchanged, so are the answers; the tables carry no proofs.

## Nominal index in the merge rule (v0.51.0)

The search for a first model of ore_ont_960 takes 50,000 steps on about 1,200 nodes, and the time per
step grows with the facts. A profile put a fifth of it in the rule that merges two nodes holding the same
nominal: for every live node and every nominal in its label it scanned all nodes. With memoization on,
`findAwake` now builds, in one pass over the live labels, a map from each nominal to its nodes in
increasing order and takes the first node other than i; that is the same pair, so the search and the
answers are unchanged. The kernel does not reduce hash maps, so without memoization the rule is the
list version. Other finder changes measured beside it gave nothing (`note/rejected/2026-12-27-finder-memoization.md`).

The rule that merges two nodes standing for the same data value had the same shape and was the larger
cost in the group tests, whose graphs start from the pre-model: v0.52.0 collects the candidates of each
value in one pass, keyed by its printed form, and keeps the old test on each candidate, so the pair is
the same.

## Label sets and a cursor for the local rules (v0.53.0)

On ontologies with many subsumption tests (ore_ont_5502, 2,257 tests) the finder spent 42 % of the run
in the structural equality of concepts, through label membership on lists. Two changes remove most of
it without numbering concepts. The state keeps each label as a hash set (`FState.labS`, a hash of the
first four levels of a concept), updated by `refresh` with each new fact, so a membership test is one
hash and at most a few comparisons. And the local deterministic rules, which depend only on the node's
label and its edges to itself, keep a cursor per node (`FState.locC`): both only grow until the next
merge, which rebuilds the view and resets the cursors, so the concepts before the cursor stay done.
Both are search code; the kernel path uses the lists and no cursor.

## Merge indexes in the search state (v0.54.0)

The maps of v0.51.0 and v0.52.0 were rebuilt from all labels at every step, and values were keyed by
their printed form; on DL ontologies over 10,000 axioms that pass was about 40 % of the run. The state
now keeps both maps (`FState.nomAt`, `FState.valAt`, values by `Value.hashKey`), updated by `refresh`
with the new facts and rebuilt with the view after a merge. The rules read only entries with two live
nodes and still pick the pair of the list version.

## New entries without counting (v0.55.0)

A step puts its facts, edges and inequalities in front of the lists of the graph. `CG.delta` and
`FState.refresh` found them by comparing lengths, a walk over every list at every step. `newPrefix`
keeps that definition; its compiled implementation walks the new list until it meets the old one in
memory, which is then the same list, and counts only if it never does.

## Learned conflicts in the label sets (v0.56.0)

Before every step the search with learning looks up the conflicts it has learned. It now takes the
step first, so the search state is up to date with the graph, and confirms the facts of a candidate
conflict in the label hash sets of the state instead of the fact list. The lookup is search code: a
conflict it finds becomes part of a refutation that is checked at the end. Without memory (kernel
proofs) the lists are used as before.

## Checked certificates for EL subsumptions (v0.57.0)

The EL saturation of v0.49 gives a candidate model, which refutes the non-subsumptions once the
checker accepts it. The subsumptions that hold now come from a certificate: `Dali/ELBuild.lean`
saturates on concepts and records the rule and premises of every fact C ⊑ D; `ELCert.check`
recomputes the steps, and `ELCert.check_sound` proves that every fact of a checked certificate holds
in every model of the knowledge base. The classifier reads unsatisfiable names and subsumptions
between names from it, each with its proof, before any tableau test. The certificate is built for
every ontology: its facts are valid outside EL too, only fewer.

## The EL model with nominals and disjointness (v0.58.0)

The canonical model of v0.49 now covers OWL 2 EL with individuals: each nominal {a} is a name with
its own context, the model maps a to that node, and C ⊑ ¬D is saturated as C ⊓ D ⊑ ⊥. Where EL with
nominals would need two contexts merged, the model does not satisfy the axioms and the checker
refuses it, so the reasoner falls back to the pre-model search and the tableau. `checkLocal` checks an
assertion only at the node of its individual.
v0.58.1 checks the assertions through `assertsRef`, which finds the node of a nominal in a hash
map, and scans the backward rows for an ∃ only at nodes with an incoming edge of the role.
v0.58.2 reads the axioms cited by a certificate from an array built once per check; the list
index of before made the check quadratic in the number of axioms. v0.59.1 takes the set of
successors out of its hash map before adding an edge (`EL.addTo`), so that it is not copied.

## Nominal merging in the EL model (v0.60.0)

When the EL saturation puts a nominal name m among the subsumers of x, x and the individual of m are
the same element whenever x is not empty. The saturation then keeps S(x) and S(m) equal, and the
model gives x the node of the least nominal name among its subsumers, so `SameIndividual` and
C ⊑ {a} hold in it. When x is empty the merge is more than follows, and the checker refuses the
model. Checking {a} ⊑ {b} compares the two nodes from the hash map of nominals.

## Large ABoxes (v0.59.0)

Preparation removes duplicate nominals and absorbed items with a hash set (`dedupH`, proved equal to
`List.eraseDups` and put in by `@[csimp]`). For an ABox of 1,000 or more individuals that the EL model
does not cover, `Dali/Abstract.lean` groups individuals by their asserted concepts and kinds of
assertions, searches a model of one representative per type, and unfolds it; `Graph.checkLocal`
decides. When the TBox has data ranges and no nominal, the names are then classified against the TBox
with models that have no data value, which `KB.not_sub_of_valueless` shows may be joined with a model
of K. Blocking tests compare 64-bit signatures of labels before the labels.

## Group size and the chain rule (v0.61.0)

Group tests (v0.48) ramp to 32 names and then probe: four groups of another size (a factor of 4)
replace it only if a covered name costs a fifth less. The chain rule of `findAwake` keeps the first
path to each end point and builds the neighbor list once per node.

## Local label and role indexes (v0.61.1)

The local model checker looks up atomic concepts in the same label sets as the indexed checker.
The index from class to nodes narrows the candidates for an inclusion. The index from node to
classes bounds the cost of each membership test even when a node carries the entire vocabulary.

A role inclusion holds on the graph if it holds on both role lists contributed by every edge.
This is a sufficient test on distinct edge roles, with the original neighbor check as fallback
(`closedRoles_ok`). For chain steps and local existential restrictions, `roleRows` groups
successors by role at each node, including inverse contributions. Its membership theorem
identifies the resulting relation with `related`. Bounds checks still exclude out-of-domain nodes.
After merging nominals, the EL model builder omits edges covered by the forward role
closure of an edge it already kept on the same pair. This is a search optimization.
The resulting graph must pass the same checker.

## Hybrid classification of DL TBoxes (v0.62.0)

A certificate can prove a subsumption using any subset of the premises. A counterexample
must satisfy all of them. After the assertion split, `classificationModel` tries an EL
projection of the TBox, while `ELBuild` and `ELCert` continue to use the original TBox.
If the graph passes `Graph.checkLocal` for the original TBox, its nodes witness
satisfiability and prune candidate rows by the existing model refinement. Unresolved
tests follow the ordinary tableau path, including group-size probing.

The model builder adds inverse edges to its work list. If the first graph fails, a
second attempt can exclude a context by putting bottom in its label. An unsupported
right side can block its source. For a universal or upper bound, require a relevant
edge before blocking. For a functional restriction, exclude sources with multiple
targets. These are sufficient heuristics for dropping contexts, never proofs of
unsatisfiability. The graph checker can establish a positive upper bound by verifying
that all targets coincide (`Graph.oneTarget_bound`). If that fails it counts the
qualifying nodes in the domain as before.

## Shared witnesses for functional roles (v0.63.0)

Suppose the graph contains two edges from x under r and the TBox makes r
functional everywhere. Identifying the two target nodes globally could
transfer facts to unrelated sources. Instead, make a new context whose
initial subsumers are both fillers. Redirect existential requirements at x
under r and its subroles to that context. Saturate again so that, for
example, a conjunction in the new label can trigger further inclusions.

The builder caches contexts by sorted sets of original filler identifiers.
After at most six saturation passes it gives up. It skips this attempt for
a functional role with an explicit inverse, since redirecting existential
requirements alone cannot redirect edges generated backwards. On failure
the restricted model and tableau paths of v0.62.0 remain available.
Only a successful whole-TBox check supplies a model. No new proof rule
or change to the group-size probes was needed for this step.

## Universal restrictions in classification (v0.64.0)

The new certificate step `exAll` reads two earlier facts by array index.
Given an existential and a universal on the same source and role, it
retains the existential witness and conjoins the two fillers. The proof
uses the universal on that precise edge. The writer indexes the requested
conclusions on left sides by both possible incoming facts, so either
premise can arrive first. It builds no unbounded sequence of conjunctions.

A separate graph proposal handles universal restrictions whose fillers
are names when no role axioms generate additional edges. For each
existential demand, collect the applicable universal fillers at the source.
If the current target lacks any required name, construct a context seeded
with the old filler and all the required names. Redirect that demand only.
Several sources can use a context with identical seeds. Rebuild the
closure and check the resulting graph against the original TBox.
The negative result on inverse functionality is recorded separately.

## Single-entry blocking updates (v0.64.1)

The blocking pass visits parents before children. At node j, the prefix of
statuses has length j. The old refresh appended a status, read entry j and
then appended the result to the original prefix. Keeping that prefix alive
caused a copy for the temporary append. Now `CG.statusAt` returns the entry.
Both the initial view and the incremental refresh append it once. When
role chains or a change in pairwise blocking require a full pass, refresh
also indexes dead nodes and roots for that pass. Search order and the
proof checker are unchanged.

## Incremental neighbor scans (v0.66.0)

In v0.66.0 the tableau keeps universal restrictions in label order and remembers which nominal links already have witnesses. A merge rebuilds both indexes. The checker is unchanged.

## Checked ABox proposals (v0.67.0)

In v0.67.0 a large ABox can use a single object and separate literal nodes. When disjoint classes rule this out, EL saturation can supply a shared node per type. Both proposals require a full model check before the assertion split.

## Early rejection of functional collisions (v0.68.0)

In v0.68.0 hybrid classification can reject a graph as soon as a functional role has two targets that will remain distinct. A restricted attempt can then omit the source. The checker validates the remaining graph against the entire knowledge base.

## Large ABoxes with functional data properties (v0.69.0)

In v0.69.0 large assertion sets can retain separate subjects for functional data properties. The checker uses an indexed value table for literal assertions and a proved hash-set implementation of the distinctness test.

## Transitive superroles by direction (v0.70.0)

In v0.70.0 the tableau records which transitive roles can carry a universal restriction along each edge direction. It reuses that list across neighboring labels. The checker still checks each propagation against the role axioms.

## Checked models for unions (v0.71.0)

In v0.71.0 the classifier can try the first and last alternatives of a union in separate models. Only a checked model can rule out a subsumption. The proof search still handles unresolved pairs.

## Early exit for exhausted saturation budgets (v0.71.1)

In v0.71.1 saturation stops as soon as its two queues contain more work than the iteration budget allows. On ORE 9835 this lets classification reach the tableau within 12 GiB. The task still times out.

## Speculative subset blocking with inverses (v0.72.0)

In v0.72.0 classification can try folding repeated labels onto earlier live nodes even with inverse roles. The model checker rejects folds that violate a predecessor constraint. Unresolved individual tests retry with ancestor blocking.

## Pending nodes in the tableau (v0.73.0)

In v0.73.0 each local tableau rule keeps its pending nodes in order. A new edge can complete a two-edge chain starting one hop away. A forced merge copies the new facts and edges into the search indexes. The checker stays unchanged.

## The top data property in OWL 2 DL (v0.74.0)

In v0.74.0 Dali handles owl:topDataProperty in its OWL 2 DL position. Every data property is a subproperty of it, so the reader can discharge that inclusion even in a query.

## Ordered facets on real numbers (v0.75.0)

In v0.75.0 the readers handle bounds on owl:real and accept a quoted tilde in string patterns. Rational endpoints partition irrational values into open intervals shared by premises and queries.

## Datatype definitions across documents (v0.76.0)

In v0.76.0 a query can use a datatype defined in another document with different prefixes or local RDF nodes. During classification the functional reader can drop isolated data property ranges. An undefined custom datatype that constrains an actual value still needs a definition.
