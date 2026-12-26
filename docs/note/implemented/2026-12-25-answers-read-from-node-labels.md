---
created: 2026-12-25 16:53 -0800
author: baojie
issue: -
context: profile-driven optimization rounds after v0.30.0
---

# Note: Read candidates and satisfiability from node labels

Status: implemented

Version: v0.31.0 (500814e), v0.33.0 (2b0c469)

## Problem

`refine` evaluated every name at every node of every checked model, and the satisfiability phase searched every node of every model for each name.

## Decision

`refine` scans the labels of each node through `nameIndex` and clears candidate rows in place.
The satisfiability phase keeps a hash set of the atoms that label some node. A name found there has its witness node in the models, so the certificate is unchanged. Unproved search code.

## Alternatives

| Alternative | Why not |
|---|---|
| Candidate sets as bitsets over integer ids | planned after v0.30.0; reading the labels removed the cost in `refine` without it |

## Consequences

- v0.31.0: EL profile tasks 10 to 25% faster. v0.33.0: EL and DL profile tasks 15 to 35% faster than v0.32.1.
- v0.33.0 was first recorded as a slowdown (4728f87) and dropped, because of a wrong baseline; see [measurement rules](2026-12-25-measure-against-committed-parent.md).

## Sources

`docs/2026-12-25-profile-ore.md` steps 2 and 4, commits 500814e, 4728f87, 2b0c469. Written after the fact on 2026-12-25.
