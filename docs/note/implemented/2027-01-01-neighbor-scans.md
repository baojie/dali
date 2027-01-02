---
created: 2027-01-01 22:30 -0800
issue: 2569
context: Roadmap §3.6, D5a
---

# Reuse neighbor scans

Status: implemented

Version: v0.66.0

## Problem

A newly added fact can wake a high-degree neighbor. Scanning all its
neighbors' labels again spends time on unrelated concepts and previously
satisfied requests. The nominal link scan also looked up the target by
walking the entire graph.

## Decision

Keep the universal subsequence in label order in FState. Stop after a
local action, or after universal propagation, before looking for a domain
action. Use the least live entry of the nominal index and resume link
search at the first pending concept. Reset cursors on disappearance or
reappearance. Mark completed expansion scans until a local or adjacent
change. Merges rebuild the view. Without parents, an incremental step
adding no nodes cannot change blocking or the dead set.

## Alternatives

| Alternative | Why not |
|---|---|
| Group by role | Would need to restore label order across matching superroles. |
| Skip any previously seen neighbor | A new universal restriction can change the first applicable action. |
| Optimize only universal propagation | The nominal link scan occurred in seven of the first fifteen samples on 11207. |

## Consequences

The additional arrays cost space per node. The kernel still has the list
path. Neither justifications nor model checks changed. Shorter type search
can still end in an unknown result.

## Sources

[Profile and timings](../../summary/2027-01-01-neighbor-scans.md)
