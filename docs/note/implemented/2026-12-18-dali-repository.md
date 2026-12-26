---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: moving the prototype out of the internal lab repository
---

# Note: A separate repository named Dali Reasoner, with its history in English

Status: implemented

Version: v0.5.1 (45f56a2, c57e783, 72b62dc)

## Problem

The reasoner was to become an open-source, international project, but lived as a lab experiment
with comments, messages, example vocabulary and history in Chinese.

## Decision

- Name: Dali Reasoner, after the Dali court, the highest court in imperial China; the character also
  means "reason". Written in full, with `dali-reasoner` as repository name, because NVIDIA DALI
  dominates the bare name.
- The prototype history was imported with its tags; the module `ALC` became `Dali`. License Apache-2.0.
- All old versions were translated one by one and the history was rewritten, so that history and
  documents are English only. Each translated version was built and compared with the original:
  same demo answers and test counts.

## Alternatives

| Alternative | Why not |
|---|---|
| Glaux (Greek for the little owl, a pun on OWL) | Recommended at first; the author chose Dali |
| Baima, Tyto, Tuiguan, Mingbian | Baima needs explaining and Tyto collides with a company; Tuiguan and Mingbian were Chinese-context names, not suited to an international project |
| A Rust or oxidation pun | Existing projects already use that line, including another Lean plus Rust OWL 2 DL reasoner |
| Keep the Chinese commits under an English head | The history had to be in English too |

## Consequences

- Commit hashes of v0.1.0 to v0.5.0 differ from those in the old lab repository.
- The rewrite needed a force push to a protected branch; later work uses ordinary pushes.

## Sources

CHANGELOG 0.5.1; README; commits above; development logs of 2026-12-18 and 2026-12-19. Written after the fact on 2026-12-25.
