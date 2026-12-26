# skills/gene: how recurring work is done here

A gene is a procedure that can be followed: when to use it, the steps, the checks and counterexamples. A
note (`docs/note/`) records one decision; a gene is what to do the next time.

File name `<PREFIX><number>-<slug>.md`, with the front matter of the existing genes. A number is never
reused. Raise `version` and `last_revised` when a gene changes.

| Gene | What | When |
|---|---|---|
| [DOC1-docs-follow-code](DOC1-docs-follow-code.md) | Bring tutorial, lecture notes, slides, README and changelog up to the committed code | After a release or a new or dropped technique |
