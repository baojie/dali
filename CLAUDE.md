# Dali Reasoner — notes for coding agents

A description logic reasoner (currently SHOIQ) in Lean 4 whose answers carry proofs or kernel-checked counter-models.
Design notes: `docs/design.md`. History: `CHANGELOG.md`.

## Rules

- **Lean core only**: no Mathlib, no `sorry`, no `native_decide`. `#print axioms` on the main theorems
  (`run_sound`, `Graph.check_sound`, the example theorems) must show only `propext`, `Classical.choice`, `Quot.sound`.
- **Soundness lives in the checker, not the search**: rule finders, heuristics and optimizations may be unproved
  as long as every step is checked by `exec` (justifications) and every "satisfiable" answer is a finite model
  checked by `Graph.check_sound`. New optimizations should keep this shape: prove that whatever they add is
  entailed by the KB, and let the checker vouch for models.
- **English everywhere**: code, comments, messages, docs, commit messages. American spelling.
  Exception: the Chinese edition of the public course (`course/zh/`, and the Chinese home page).
- **Course** (`course/`): only LaTeX and BibTeX sources of the course material, in an English and a Chinese edition that keep
  the same structure. PDFs are not committed; `scripts/publish-course.sh` uploads them to the GitHub release `course`.
  Every update changes both editions in the same change; neither is allowed to lag. The only
  language-specific part is the glossary in the Chinese edition.
  Every written lecture has a Beamer deck (`course/<lang>/slides/`). The course home page is
  `site/` (https://dali.baojie.dev in English, /zh/ in Chinese), written by `scripts/course-site.py`; edit the script, not the page.
- **Versioning**: bug fixes bump the patch version, new features bump the minor version. Update
  `lakefile.toml`, `README.md` and `CHANGELOG.md` together. Commit (and tag) once per new expressivity or optimization.
- **Tests**: `lake build dalitest` must be built explicitly (`lake build` builds only `dali`), then
  `.lake/build/bin/dalitest`. Random-test counts are regression baselines: any change in them must be explained.
- **Notes**: every substantial change leaves a note in `docs/note/` (format and states:
  `docs/note/README.md`), committed with the change. A tried and dropped change goes to `rejected/`.
- **Summaries**: every round of optimization and every experiment ends with a summary in
  `docs/summary/` (`docs/summary/README.md`), also when the result is negative.
- **Memory**: kernel `decide +kernel` proofs that run the reasoner can take many GB. Cap local builds,
  e.g. `systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 lake build` (`ulimit -v` breaks Lean's threads).
- **Third-party test data and code**: Pellet is AGPL — read it for ideas, do not copy code. Do not vendor
  test suites into the repo; fetch them with a script.
- **No personal information** in the repo (names, emails, home-directory paths, machine names).
