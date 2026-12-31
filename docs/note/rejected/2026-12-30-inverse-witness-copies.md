# Copying witnesses for inverse functional roles

Status: rejected because per-node copies hit the size bound and paired
contexts still violated functionality in the whole-TBox check.

For a functional role r with inverse s, an s-successor shared by different
sources acquires several r-successors. The v0.63.0 merge redirects forward
existential requirements. It cannot redirect the edges generated backwards.

We tried copying a conflicting filler once per source and role. Copies
became sources themselves. Indexing copies by filler context and original
predecessor context instead kept the proposal smaller. But two distinct
nodes of one predecessor context may still share a copy. The inverse
edges then require equality of actual nodes. Reusing a context alone
does not establish that equality. Keep the restricted model and tableau
fallback. See the [bounded experiment](../../summary/2026-12-30-inverse-witness-copies.md).
