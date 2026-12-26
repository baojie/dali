---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Making the project public
---

# Note: publish to GitHub with the history unchanged

Status: implemented

Version: 0.26.0 history and tags; 0.27.0 pushed to both remotes

## Problem

The history held author email addresses in commit metadata. Earlier handoffs had recorded that
publishing needed the author's decision and possibly a history rewrite.

## Decision

The author decided to open the source and publish the history as it is, to
https://github.com/baojie/dali. Releases go to both the internal remote and GitHub (main and tags).
Source files, tests and documents still carry no personal information.

## Alternatives

| Alternative | Why not |
|---|---|
| Rewrite the history before publishing | The author chose to publish it unchanged. |

## Consequences

Commit author metadata is public by decision; the pre-commit privacy check applies to content.
Research notes on related work are kept outside the repository.

## Sources

The agent session record of 2026-12-24. Written after the fact on 2026-12-25.
