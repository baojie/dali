# Gap review of the technical report

## Question and baseline

What does the LaTeX report (`docs/report/`) leave out or get wrong, compared with git history, the
change notes, the summaries and the agent session record? Baseline: commit f681390 (v0.35.1).

## Method

The session record up to 2026-12-25 was read while backfilling `docs/note/` (by commit range), and
the report was then compared with the notes, the summaries and the dated documents. Work that was
still uncommitted in other sessions is outside this review.

## Added to the report

- A development-method section: staged test gates, errata with checked certificates, what the
  checker does not protect.
- Lean performance pitfalls and the two measurement errors; neither was in any report section.
- A table of suite results by version (0.12 to 0.27).
- Dropped attempts: bit-mask prefilter, hashed trigger index, nominal successors always first,
  single clash for large cardinalities.
- Qualifications: the 180 s to 54 s figure is against v0.29.0; Approved 350 needs an unloaded
  machine; DL'98 31 is 29 exact and 2 errata.

## Still open in the report

- Effects of single optimizations: added after the ablation, see `2026-12-25-ablation.md`.
- Citations: bibliographic data was checked, the attribution of techniques to papers was not.
- No figures from a full ORE run after v0.35.0.

## Inconsistencies found in repository documents (not changed)

| Where | Problem |
|---|---|
| `CHANGELOG.md` 0.9.0 against `docs/design.md` v0.9 | 34 against 21 of 55 disagreeing bike1 entries |
| `README.md` | says seven large-cardinality tests are unknown, its table shows 5 |
| `README.md` | says three Extracredit timeouts, its table shows 4 |
| `CLAUDE.md` | "currently SHOIQ", the reasoner is SROIQ(D) since v0.15 |
| `docs/design.md` "Roadmap", "Known limitations" | lists work since done |
| `docs/design.md` | no sections for v0.30.0 to v0.34.0 (only the profile document) |
| `docs/design.md` v0.22 | does not say that v0.24 removed late proof rebuilding from the main search |
| `docs/2026-12-19-test-suite-plan.md` | says every OWL 2 test has RDF/XML; some have functional syntax only |
| `docs/2026-12-25-profile-ore.md` step 3b | a superseded v0.32.0 table is left after the closing rule |
| `docs/2026-12-25-performance-comparison.md` | gives only two of the commands needed to reproduce |
| `docs/2026-12-24-roadmap.md` item 1 | "seven tests remain", two of them marked done |

## Next

Fix the table above in a documentation pass; verify the citations against the papers.
