---
id: DOC1-docs-follow-code
group: DOC
born: 2026-12-25
origin: "Request to bring tutorial, lecture notes, slides, README and changelog up to the current code. The catalogue of techniques, the case studies of four lectures and a README section had fallen behind after two releases."
version: 2
last_revised: 2026-12-25
---

# DOC1 docs-follow-code: bring every reader-facing text up to the committed code

**Definition**: after code changes, five texts are checked against the **committed** code and updated in one
change: tutorial, lecture notes, slides, README and changelog. The course also has two languages, which
change together.

## When

- A version is released, or a technique is added, removed, or tried and dropped.
- Someone asks to "update the docs". Not needed for edits that change no behavior, result or interface.

## Steps

1. **Fix the baseline.** `git status`, `git log`. Uncommitted work of others is neither described nor
   staged. List what changed since the docs were last synced:
   `git log --stat <last sync>..HEAD -- Dali '*.lean' scripts lakefile.toml docs`.
   Negative results count: look in `docs/note/rejected/`, `docs/summary/` and `docs/*.md` for measurements.
2. **Tutorial.** Never edit `docs/tutorial*.md`. A new command or feature the tour does not show goes into
   `scripts/tour_lessons.py`, then
   `python3 scripts/tour.py --markdown --lang en > docs/tutorial.md` (and `zh` to `docs/tutorial.zh.md`),
   and `PYTHONPATH=scripts python3 -B -m unittest tests.test_tour`. It needs `lake build daliowl`
   (cap the memory, see `CLAUDE.md`).
3. **Lecture notes.** Read every "Case study: Dali" section, not only the lectures that seem affected:
   `grep -n Dali course/en/lectures/*.tex`. Look for sentences of the form "Dali has no …" and "not
   measured": they are the ones that go stale.
4. **Slides.** Each changed case study has a matching frame in `course/<lang>/slides/`.
5. **Catalogue.** Edit the table in `scripts/course-catalogue.py` (status, remark, first version tag), then
   run it. Do not edit `a1-catalogue.tex`. If the number of rows changes, change `TECHNIQUES` in
   `scripts/course-site.py` and run that script too.
6. **README.** Status line, results, test commands, layout table, expressivity table. Read it whole once:
   repeated or empty sections do not show up in a diff.
7. **Changelog.** Every user-visible change since the last release is under `[Unreleased]` or its version,
   including the course and the site.
8. **Versions.** If the version moves, `lakefile.toml`, `README.md` and `CHANGELOG.md` move together.

## Writing the lectures

- Depth is that of a graduate course, not an outline: background and history, connected prose, proofs or
  arguments, worked examples, figures, exercises. At least 14 pages of notes and 55 to 60 slides a lecture.
  Reading lists are bullets, one source each. Verify every reference online before publishing.
  Present the basic logic (ALC) completely before any extension.
  Read comparable public courseware first; take structure from it, never text or figures.
- Introduce code in words before showing it: what problem it solves and how to read its syntax; after it,
  what the result means. A lecture or deck that goes straight to code is not finished.
- Show an algorithm on a worked example with pictures, one per step. Figures are TikZ files in
  `course/common/figures/`, with symbols only so that both editions share them; `course-web.py` turns them
  into SVG.
- Do not organize material around versions of a standard when the reader only needs the current one.

## Checks before finishing

- Both editions changed: `git diff --stat course/en course/zh` lists the same files.
- The changed lectures compile: `tectonic` on `course/<lang>/notes.tex` and the changed decks.
- Every number written into a text is copied from a note, summary or measurement in the repository.
- No personal information: the check in `CLAUDE.md`.
- After committing, `scripts/publish-course.sh` republishes PDFs and site (only when publication is wanted).
  Do not edit that script while it runs.

## Counterexamples

- Updating only the lectures named in the changelog: the lecture on parallelism still said the GPU
  assessment had not measured anything, after a parallel experiment had been recorded in `docs/`.
- A Lean lecture that was nine code blocks with one line between them, and a tableau lecture without one
  picture of an expansion: both were rejected by the first reader.
- Editing `a1-catalogue.tex` by hand: the next run of the generator drops the edit.
- Describing code that is only in the working tree: the reader cannot run it.
- Trusting that the generated tutorial is current because the file exists: compare it with the generator.
