---
created: 2026-12-27 19:30 -0800
author: baojie
issue: -
context: roadmap 3.6 (L1), the DL ontologies up to 10,000 axioms that still time out
---

# Note: a cheaper hash of concepts for the label sets

Status: rejected

## Problem

With v0.56.0 and subset blocking through the label hash sets (not taken), hashing concepts
(`Concept.hashUpTo 4` and the string hash of every name in it) was about 20 % of the ore_ont_7216
profile. Names are IRIs with long shared prefixes.

## Tried

- A: hash a name from its byte length and its last 16 bytes instead of the whole string.
- B: A, and hash concepts only two levels deep instead of four.

## Result

Paired, same machine, same time, byte-equal output: v0.56.0 / A / B

| ontology | v0.56.0 | A | B |
|---|---|---|---|
| ore_ont_9540 | 255 s | 275 s | 296 s |
| ore_ont_5502 | 92 s | 98 s | 94 s |
| ore_ont_960 | 101 s | 105 s | 105 s |

Both are slower: more collisions in the label sets cost more concept comparisons than the shorter
hashes save. A cheaper hash needs the hash stored with the concept (computed once when the concept is
built), not a weaker one.
