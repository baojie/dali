---
created: 2026-12-25 21:00 -0800
author: Jie Bao
issue: -
context: the README was out of date and gave readers no way to try the reasoner
---

# Note: command line and bilingual tutorial

Status: implemented

Version: v0.40.0

## Problem

A new reader could run only the fixed demo and the test programs. There was no way to ask a question
about one's own ontology, and nothing that introduced what a reasoner can do.

## Decision

- `scripts/dali.py` turns a question into the existing normalized task: "can C have a member" is a
  consistency check with a fresh individual of type C; subclass and type questions are entailments.
  Class expressions are Manchester syntax and go through the existing reader.
- `daliowl` prints the model, already accepted by `Graph.check`, when asked (`"show": true`). This is
  display code in the untrusted front end; no theorem changes.
- `scripts/tour.py` and `tour_lessons.py`: ten lessons of growing expressivity, both languages in one
  table. The markdown pages are generated, and `tests/test_tour.py` checks each announced answer.

## Alternatives

| Alternative | Why not |
|---|---|
| Lessons as Lean files with theorems | Readers would have to know Lean before seeing what a reasoner does |
| Hand-written tutorial pages | Two languages of copied output would drift from the program |
| A web page | The request was for the command line |

## Consequences

- The command line needs Python 3.10 (`match` in the readers).
- Counter-models show stored edges only; edges implied by the role box are not listed.
- Lesson 10 found that removing `not (previous some owl:Thing)` leaves an ontology with a finite
  model (a cycle) on which the reasoner still answers unknown. The exercise was changed; the gap
  is the known incompleteness with inverses and counting and is still open.

## Sources

The request, the README at v0.39.0, and runs of every lesson and exercise on 2026-12-25.
