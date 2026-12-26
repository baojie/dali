---
created: 2026-12-25 17:00 -0800
author: baojie
issue: -
context: Looking for more speed after 0.19.0
---

# Note: a bit-mask prefilter in the search

Status: rejected: it gave no speedup

## Problem

After 0.19.0 concept comparison and label lookups still mattered on the remaining hard inputs.

## Decision

A bit-mask prefilter was tried between 0.19.0 and 0.20.0. It was not released and the repository
stayed at 0.19.0. What exactly it masked is not recorded.

## Alternatives

| Alternative | Why not |
|---|---|
| Look at the structure of the search for the remaining timeouts | This was done next: branches against graph size on WebOnt 201, 501, 661, which led to 0.20.0. |

## Consequences

No measurements are recorded beyond "no gain". Check the build really replaced the binary before
repeating such a measurement.

## Sources

The agent session record; there is no commit. Written after the fact on 2026-12-25.
