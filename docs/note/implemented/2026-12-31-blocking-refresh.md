# Computing one blocking status

Status: implemented

Version: v0.64.1

In `FState.refresh`, a call to `CG.status` built an array just to read
the element it appended. On 15615 a debugger caught the runtime copying
the shared prefix. Recomputing fewer statuses would require new reasoning
about which nodes can change under role chains. Instead retain the same
order and conditions and extract the value calculation into `CG.statusAt`.

Once the copy was gone, list membership became visible. Build hash sets
for dead nodes and roots once for a full pass. Retain list membership for
local refreshes to avoid building an index for a single query. This
changes the search implementation only. Compare a refresh after a self
edge with an independently built view on a graph with a dead parent,
a discarded child and a live root. See the [measurements](../../summary/2026-12-31-blocking-refresh.md).
