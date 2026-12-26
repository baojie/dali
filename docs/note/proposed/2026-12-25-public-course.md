---
created: 2026-12-25 18:40 -0800
author: baojie
issue: -
context: turning the project's records into a public course on reasoner optimization.
---

# Note: a public course, "Optimization Techniques for Ontology Reasoners"

Status: proposed

Version: after v0.36.0; syllabus drafts in `course/`, all 18 lectures drafted with notes and slides. Still proposed: the
acceptance criterion that every citation is checked against the paper is not met.

## Problem

Textbooks teach semantics, calculi and complexity. The optimization techniques are spread over one
handbook chapter from 2003, system papers and theses, and we found no course or Chinese book built
around them (the search was not exhaustive).

## Plan

A free course in English and Chinese: foundations (DL, OWL 1 and 2, tableau calculi), then the
optimizations in the layers the surveys use, then reasoning services, methods beyond one tableau,
and testing and measurement. Dali's notes, summaries and ablation supply case material. LaTeX
sources in `course/`; PDFs not in git but assets of the GitHub release `course` (`scripts/publish-course.sh`),
chosen by the author on 2026-12-25.
Each written lecture also has a Beamer deck; the notes end with a catalogue of optimization
techniques marked by Dali's status. The home page is `site/`, served by GitHub Pages from the
`gh-pages` branch at https://dali.baojie.dev.
License, chosen the same day: CC BY 4.0 for the course text, Apache-2.0 for code.

## Alternatives

| Alternative | Why not |
|---|---|
| A separate repository for the course | The request places it in the Dali repository |
| Chapters following Dali's version history | The request asks for the techniques of the literature as the order |
| Chapters following one reasoner's architecture | No single system covers saturation, rewriting, modules and tableaux |
| Translating the W3C specifications as course text | The W3C document license grants no general right to make derivatives |
| Markdown or slides as the source format | The request is LaTeX only |
| Cloudflare R2 for the PDFs | Needs a payment method and a domain; GitHub Releases needs neither |
| Attaching the PDFs to the code releases | Course and code change on different schedules |

## Acceptance

Both editions cover every lecture with a small example, correctness conditions, pitfalls, measured
effects and exercises; every citation is checked against the paper; the PDFs have stable public URLs.

## Risks

- Attributions of techniques to papers are partly from memory or second-hand.
- Two editions drift apart unless changed together.
- Open: form of the programming project.

## Sources

[Survey round](../../summary/2026-12-25-course-survey.md); `course/`.

## Browsable pages and appendices

The home page offered PDFs only. `scripts/course-web.py` now converts the LaTeX sources with pandoc into
HTML pages in both languages: notes and slides of every lecture (slides as cards with a full-screen
presentation mode), the syllabus, and two appendices linked from the home page, the technique catalogue and
the full reference list. Math is MathML, so no external library is loaded. The pages are generated at
publication and are not committed; PDFs stay as downloads.

The catalogue has a new column with the first version tag of Dali that has each technique, in full or in
part, empty when Dali does not have it. There is no tag for 0.1.0, so techniques from that version show
`v0.2.0`. The tags were taken from the changelog and the history of the sources, not checked by running old
versions.
