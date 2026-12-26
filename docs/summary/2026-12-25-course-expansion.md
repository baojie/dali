# Course expansion: from outlines to lectures (2026-12-25)

A reviewer found the course too thin: a few pages per deck, little text, no background. All 19 lectures
were rewritten in both editions, after reading comparable public courseware to set the depth.

| | before | after |
|---|---:|---:|
| notes, English / Chinese (pages) | 63 / 67 | 154 / 161 |
| slide pages per edition | about 250 | 788 |

Added throughout: learning goals, background and history, correctness arguments, worked examples,
pseudocode, figures, graded exercises, annotated further reading.

## Comparable courseware
Most follow definitions, rules, one long worked example, proof. None treats implementation cost, measured
effect or certification, which stay the focus here. No public course was found with a lecture on reasoner
architecture, model size, caching, or on benchmarking and strategy selection for description logic
reasoners. Sources, by the group of lectures that used them:

### Group A
Depth is as read from the downloaded text (keyword and section reading, not cover to cover for the books).
## Lean (lecture 00)
1. Baanen, Bentkamp, Blanchette, Hoelzl, Limperg, The Hitchhiker's Guide to Logical Verification, 2023, 209 pp. https://browncs1951x.github.io/static/files/hitchhikersguide.pdf . Full course: types, induction, inductive predicates, semantics, exercises. History (Lean since 2012). We lacked: history, prose for each code block.
2. Christiansen, Functional Programming in Lean, online. https://lean-lang.org/functional_programming_in_lean/ . Programming side, many small examples. We lacked: explanation of each construct.
3. Avigad et al., Theorem Proving in Lean 4, online. https://lean-lang.org/theorem_proving_in_lean4/ . Dependent types, tactics, induction. We lacked: the trust story told step by step.
4. Lecture 00 is otherwise specific to a reasoner (checker soundness); none of the three covers a description logic model checker.
## Ontologies (lecture 01)
1. Keet, An Introduction to Ontology Engineering, v1.5, 2020, 306 pp, CC BY 4.0. https://people.cs.uct.ac.za/~mkeet/files/OEbook.pdf . Ch. 1: definitions, uses, data integration, exercises. We lacked: background, definition, motivation.
2. Kroetzsch, Simancik, Horrocks, A Description Logic Primer, 17 pp. https://arxiv.org/abs/1201.4089 . Short, examples. We lacked: a worked ontology with consequences.
3. Glimm, Kazakov, Classical Algorithms for Reasoning and Explanation in Description Logics, Reasoning Web 2019. Tasks, reductions with proofs, exercises. We lacked: proofs of reductions.
4. Bourgaux, Thomazo, Description Logics and Reasoning on Data 2: Reasoning in ALC, 96 slides. https://www.di.ens.fr/~mthomazo/2-ALC.pdf . Tasks, tableau, complexity, exercises.
5. Kazakov, Kroetzsch, Simancik, The Incredible ELK (journal paper): introduction gives the cost of classification.
## Description logics (lecture 02)
1. DL Primer (above): constructors, semantics, SROIQ restrictions.
2. TU Dresden ICCL, Foundations of Semantic Web Technologies, SS2017, OWL semantics (58 pp) and syntax (68 pp). https://iccl.inf.tu-dresden.de/web/Foundations_of_Semantic_Web_Technologies_(SS2017)/en . Translation to first-order logic with many examples.
3. Keet ch. 2-3: first-order logic and DL basics with exercises.
4. Glimm and Kazakov, section 2; tree model property. Baader and Sattler overview (34 pp): expressivity and complexity history.
What we lacked: computed extensions, translation function, bisimulation, tree and finite model properties with proofs, figures.
## OWL (lecture 03)
1. TU Dresden FSWT lectures on OWL syntax and semantics (as above).
2. Keet ch. 4: OWL, design history, profiles.
3. W3C OWL 2 Structural Specification, Mapping to RDF Graphs, Profiles, New Features. https://www.w3.org/TR/owl2-syntax/ and siblings; OWL Reference (2004). https://www.w3.org/TR/owl-ref/
4. DL Primer: relation of OWL to DL.
What we lacked: history, triple graphs, lists, declarations and canonical parsing, anonymous individuals, global restriction examples, a whole translated ontology.
## Tableau (lecture 04)
1. Baader and Sattler, An Overview of Tableau Algorithms for Description Logics, Studia Logica 2001, 34 pp. https://lat.inf.tu-dresden.de/research/papers/2001/BaaderSattler-StudiaLogica.pdf . History, ALC, number restrictions, proofs of termination, soundness, completeness.
2. TU Dresden FSWT, Tableau 1 (68 pp) and 2 (103 pp). Drawn step by step: TBox blocking, ABox, inverses, equality and pairwise blocking, functional roles, unravelling, optimizations.
3. Bourgaux and Thomazo (above): NNF, concept and KB satisfiability, complexity, exercises.
4. Glimm and Kazakov 2019: full proofs and exercises for ALC and extensions.
What we lacked: history, proofs, drawn runs for each extension, pseudocode, exercises.
Attempted and not available: Bremen course slides (server answered "Object not found").

### Group B
Opened and read (text extracted):
| Source | URL | Pages | Depth on our topics | What our old version lacked |
|---|---|---|---|---|
| Rudolph/Kroetzsch, TU Dresden, Deduction Systems, "Optimizations for Tableau Procedures" (2020; 2018 version too) | ddll.inf.tu-dresden.de/w/images/d/d5/DS2020-L4-Optimizations.pdf | slides | unfolding with stepwise example, absorption procedure, backjumping with stepwise dependency tags, caching and heuristics in one slide | stepwise worked examples |
| Horrocks, DL Handbook ch. 9 | cs.ox.ac.uk/people/ian.horrocks/Publications/download/2003/Horrocks01k.pdf | 50 | normalization functions, absorption algorithm, branching, BCP, backjumping, heuristics, caching and model merging; advantages/disadvantages of each | per-technique cost/limits, algorithms, history |
| Cwik, Univ. of Waterloo, CS848 presentation of ch. 9 | cs.uwaterloo.ca/~gweddell/cs848/Lutasz.pdf | 31 slides | overview only | - |
| Horrocks, Tobies, "Reasoning with Axioms" | arxiv.org/abs/cs/0005012 | 23 | correct absorption: definitions and proofs | correctness proof of lazy unfolding and absorption |
| Tsarkov, Horrocks, Patel-Schneider 2007 | .../2007/TsHP07.pdf | 48 | ToDo list, lazy saving, caching, ordering | numbers and reasons |
| Motik, Shearer, Horrocks 2009 | arxiv.org/abs/1401.3485 | 64 | and/or-branching, blocking, hypertableau, evaluation | evidence for blocking, DL-clause example |
| Glimm et al. 2010 core blocking; Motik, Horrocks 2008 reuse; Steigmiller et al. 2012 caching | author pages / CEUR | 15, 18, 6 | specific techniques | evaluation results |
Seen in search results only, not opened successfully: Sattler, "Day 2: Tableau Algorithms" (Bremen host, download failed), Moeller/Haarslev handbook chapter (download failed).
No university course found with a full lecture on reasoner architecture, model size or caching; depth for those follows the handbook chapter and papers.

### Group C
| Source | Where / pages | Depth on our topics | What our old text lacked |
|---|---|---|---|
| F. Baader course notes family / F. Haarslev-style KR lecture, Univ. Freiburg (KR&R ws0506, lecture 15, B. Nebel group) https://gki.informatik.uni-freiburg.de/teaching/ws0506/krr/krr15.pdf | 23 slide pages | classification: simple and smart traversal, top/bottom search drawn step by step, chain insertion with measured comparison counts; preprocessing | worked traversal example with a picture; pseudocode; insertion into chains |
| B. Parsia, Classification and experimentation, ESSLLI 2013 https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui.inst.090/Publikationen/2013/Parsia13EssliClassification.pdf | 40 | counting entailments, DAG, top-down/bottom-up, counting avoided tests on a small example | a count of tests on a concrete example |
| M. Bourgaux, M. Thomazo, Reasoning in EL (ENS) https://www.di.ens.fr/~mthomazo/3-EL.pdf | 66 | normalization rules with conservative-extension proof, saturation rules, compact canonical model built step by step, soundness/completeness proofs, ABox | normalization, a full proof of completeness, the model drawn |
| M. Bienvenu, EL handout (ENSEIRB 2022) https://www.labri.fr/perso/meghyn/teaching/enseirb2022/handout-el.pdf | 2 | rules as inference rules, instance checking by saturation | instance rules for the ABox |
| D. Calvanese, Ontology and Database Systems part 4, OBDA (Bolzano 2013/14) https://www.inf.unibz.it/~calvanese/teaching/13-14-odbs/lecture-notes/ODBS-2.4-obda.pdf | 60 | DL-Lite syntax/semantics, PerfectRef-style rewriting, mappings, impedance mismatch | the rewriting algorithm itself, canonical model argument, mappings |
| O. Ozcep, Information systems, OBDA (Luebeck 2020) https://www.ifis.uni-luebeck.de/~oezcep/teaching/SoSe2020/Informationssysteme/09-OBDA-02-Informationssysteme-SoSe2020.pdf | 79 | PerfectRef with worked steps, negative inclusions, non-rewritability via reachability, unfolding | worked rewriting with unification step |
| TU Dresden, Foundations of Knowledge Representation, lecture 5 https://ddll.inf.tu-dresden.de/w/images/7/7c/KRR-lecture5.pdf | 28 | number restrictions and nominals: syntax, semantics, translation to FOL, reasoning services | (no calculus) |
| P. Hitzler, KR for the Semantic Web, tableaux (Wright State 2012) https://www.semantic-web-book.org/w/images/d/de/W2012-10-tableaux.pdf | 63 | SHIQ tableau rules with many worked examples incl. at-most merging and blocking | worked at-most example step by step |
Tried and unavailable: Bremen ESSLLI 2012/2013 decks on EL and modularity (404), TU Dresden DL lecture 5 handout of 2017/18 (403).
Common shape: definitions, then rules, then one long worked example, then proof. None treats implementation
cost, measured effect, or certification; we keep those.

### Group D
| Source | URL | Pages | Depth on our topics | What our old version lacked |
|---|---|---|---|---|
| Glimm, Kazakov, Classical Algorithms for Reasoning and Explanation (Reasoning Web 2019; Ulm course notes) | https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui.inst.090/Publikationen/2019/GliKaz19Classical.pdf | 61 | L15: definitions, algorithms (deletion, HS tree, repairs, SAT enumeration), proofs, worked tables, exercises | pseudocode, correctness proofs, SAT method, HS blow-up example |
| Koopmann, Explaining Reasoning Results for DL Ontologies (RW 2024/25) | doi 10.4230/OASIcs.RW.2024/2025.6 (copy in course/src) | ~29 | L15: justifications (divide and conquer), proofs, size measures, interpolation, abduction | proof measures, negative entailments, abduction |
| Horridge, PhD thesis, Justification Based Explanation in Ontologies (Manchester 2011) | https://www.bcs.org/media/2146/dd-2012-matthew-horridge.pdf | 304 | L15: expand-contract, laconic justifications, masking | fine-grained explanations, expand/contract |
| Dragisic, Liu, Ontology Debugging slides (Linkoping, 2011) | https://www.ida.liu.se/~patla00/courses/OE/lectures/students/OntologyDebugging.pdf | 7 (handout) | L15: MUPS, MIPS, root/derived, repair with axiom ranking | root classes, repair |
| Baader, Penaloza, Axiom Pinpointing in General Tableaux | https://ddll.inf.tu-dresden.de/w/images/9/91/BaaPen-JLC08.pdf | - | L15: glass box, pinpointing formula, termination problem | glass box method |
| Aarhus (Brodal), Certifying Algorithms slides | https://cs.au.dk/~gerth/ae17/slides/certifying.pdf | 12 | L16: kinds of certifying algorithms, many examples (gcd, flow, planarity) | more examples, strong/weak |
| McConnell et al., Certifying Algorithms | (copy in course/src) | - | L16: theory | |
| Lee, Sattler, Parsia, Reasoner Verification slides (UKON 2016) | https://ce.ncl.ac.uk/media/sites/conferencewebsites/ukon2016/6-Reasoner_Verification.pdf | 16 | L16: differential testing with justifications | adjudication method |
| Beyer, Lowe, Wendler, Reliable benchmarking (STTT 2019) | https://www.sosy-lab.org/research/pub/2019-STTT.Reliable_Benchmarking_Requirements_and_Solutions.pdf | 29 | L17: requirements, limits, presentation, plots | resource measurement, plots |
| Heiser, UNSW COMP9242 performance lecture 2025 | https://cgi.cse.unsw.edu.au/~cs9242/25/lectures/07a-perf.pdf | 47 | L17: statistics, benchmarking crimes | statistics |
| Hoos, Hutter, IJCAI-13 tutorial slides | https://www.cs.ubc.ca/~hoos/PbO/Tutorials/IJCAI-13/ijcai-13-t-slides.pdf | 196 | L18: selection, VBS/SBS, time slicing, sequential schedules | algorithm selection framework |
| Xu et al., SATzilla | https://arxiv.org/pdf/1111.2249 | 42 | L18: portfolio construction with pre-solvers and features | pre-solvers, feature cost |
| Kotthoff, Algorithm selection survey | https://arxiv.org/pdf/1210.7959 | 37 | L18: taxonomy | |
No public university slides on benchmarking or strategy selection specifically for DL reasoners were found.

## Second round (same day)
Every lecture was raised to at least 14 pages of notes and 55 slides: notes 265 / 276 pages (English /
Chinese), 1132 slide pages per edition. Owner requests taken in: plain-language model theory in lecture 2,
all tableau expansion rules in lecture 4 (ALC complete first, then one extension at a time), reading lists
as bullets. The Description Logic Handbook was read in full for gaps: 73 items, five new catalogue rows
(71 techniques now, with the rows checked again against the code of 0.41).

## References
All entries of `course/refs.bib` were checked online for title, authors, year, venue and pages (Crossref,
OpenAlex, DOI resolution, arXiv, publisher and author pages). No entry was found to be invented. Fixed: one
page number (hst2000), one dead link replaced by its DOI, duplicate keys for three Handbook chapters. This
checks that a source exists and is described correctly, not that every statement attributed to it is in it.

## Not verified
- Statements resting on background knowledge: remarks on Mytkowicz, Kalibera and Jones, Fleming and Wallace,
  Luby, Huberman, Gomes and Selman, ParamILS, SMAC and the DL'98 set (lectures 17, 18).
- The new worked examples, several short proofs, counterexamples and pieces of engineering advice are the
  course's own, checked by hand, not with a reasoner.
- The text has not been reviewed line by line by a human.
