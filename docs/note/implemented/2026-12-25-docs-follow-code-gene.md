# Note: a gene for keeping the documents in step with the code

Status: implemented
Version: after 0.40.0

The tutorial, the lectures, the slides, the README and the changelog describe the same code and drifted
separately. The procedure that syncs them is written once, in `skills/gene/DOC1-docs-follow-code.md`, and
`CLAUDE.md` points to it. The generator of the technique catalogue moved into the repository
(`scripts/course-catalogue.py`), because a step of the procedure depends on it.

Alternatives: a longer rule in `CLAUDE.md` (it is read on every task, the steps are needed rarely); a test
that fails when documents are stale (only the tutorial can be checked mechanically, and its answers already
are, by `tests/test_tour.py`).

Watch out: the gene is followed by hand. When a step stops matching the repository, fix the gene.
