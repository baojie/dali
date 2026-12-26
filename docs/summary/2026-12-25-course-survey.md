# Course preparation: surveys, existing material, hosting

## Question and method

Which surveys can order a course on reasoner optimization, what teaching material already exists,
and where can the PDFs be published for free? Three parallel web searches on 2026-12-25: tableau
optimizations, later reasoning techniques, and courses, books, W3C documents and storage.

## Results

**Surveys.** The entries with checked bibliographic data are in `course/refs.bib`.
- Read in full: Tsarkov, Horrocks and Patel-Schneider 2007 (best backbone), Horrocks' handbook
  chapter, Horrocks' 1997 thesis, Steigmiller's 2016 thesis (widest recent overview), the
  hypertableau paper, the Konclude system description, the 2012 classification paper.
- Bibliographic data only for most newer sources (consequence-based, query answering, modularity,
  incremental and parallel reasoning, explanation, benchmarking, learned heuristics, verification).
- Not found: a tableau optimization survey after about 2010; any survey of realization, modularity,
  algebraic methods, portfolios, verified reasoners or GPU ontology reasoning; a free copy of the
  consequence-based survey.
- Not obtained: the journal version of Horrocks and Patel-Schneider 1999 (free predecessor exists),
  the Pellet paper.

**Teaching material.** The closest existing treatment is the 2003 handbook chapter. The closest
university course found has password-protected materials. None of the course material seen states
an open license. No Chinese textbook or course on reasoner optimization was found; Chinese academic
and course platforms were not searched.

**Hosting** (from the providers' pages, nothing was signed up for):

| Option | Free tier | Needs | Note |
|---|---|---|---|
| Cloudflare R2 with a custom domain | 10 GB, free egress | payment method, a domain in the account | recommended |
| GitHub Releases | 2 GiB per file | nothing more | fallback; stable `releases/latest/download/` URL |

No dependable free first-class option for mainland China was found without an ICP-filed domain;
test any choice from there before announcing.

## What it shows and does not

The layering preprocessing, satisfiability, classification is well supported for tableaux. The order
of the later lectures is our own. The Chinese glossary is not checked against a terminology service.

## Next

Hosting was settled the same day: GitHub Releases. License: CC BY 4.0 for text, Apache-2.0 for code. Next: read the sources of each lecture before writing it; check attributions.
Plan: [note](../note/proposed/2026-12-25-public-course.md).
