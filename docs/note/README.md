# docs/note: change notes

Why a change was made, what it was weighed against, and what to watch out for. The mechanism follows
memex `ref/note/`: **the path is the state**, and every note says **which alternatives lost and why**.

| Directory | State |
|---|---|
| `proposed/` | not implemented, or only partly |
| `implemented/` | in effect; keep its facts (paths, defaults) in step with the code, do not rewrite the decision |
| `rejected/` | tried or considered and dropped; the reason goes on the `Status:` line |
| `archived/` | finished and unlikely to guide future work; frozen |

## Rules

- **Every substantial change leaves a note**: behavior, interfaces, formats, algorithms,
  optimizations, proofs of new statements, process. Mechanical or purely local edits need none.
  A negative result is substantial: it goes to `rejected/`.
- Write the note with the change, and commit them together.
- File name `{state}/{yyyy-mm-dd}-{topic}.md`, dated when the change was first proposed.
  No note at the top level: it holds only this file and [`_TEMPLATE.md`](_TEMPLATE.md), which is the
  one definition of the format.
- Check first whether a note already covers the change. A reversed decision gets a new note that
  links to the old one.
- No personal information: no names of people or machines, no home-directory paths, no transcript
  quotes. A user name as `author` is fine.
- No index; the directory tree is the list.

## Notes and summaries

A **note** is about one decision. A **summary** (`../summary/`) is written when a round of work ends:
what was done, what was measured, what is left.
