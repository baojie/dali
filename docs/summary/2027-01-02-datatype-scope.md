# Datatype declarations and classification on ORE 1270

The source has 30 custom datatype declarations and no datatype definitions.
Its 66 data property ranges are the only logical uses of those 66 data
properties. The same IRIs also occur as individuals. The v0.75.0 reader
stopped at an unknown datatype. The new reader retains the individual
facts and sends 9,311 class names to the worker. It reads 116,703
inclusions, reports a one-node abstraction, then 40,125 individuals and
35,029 types. It reaches the consistency tableau and times out at 180 s
with no output. This resolves the input failure only.

Use the same one-worker, trace-enabled 12 GiB scopes without swap as in
the [triage](2027-01-02-pure-dl-triage.md). All 83 Python tests passed.
They include nested definition cycles, a goal with a different prefix
map, a blank RDF node in the defining graph, punning, and active data
properties with incompatible ranges. The CLI and ORE classification
paths both exercise the reduction. The worker is byte-identical to
v0.73.0.

On regenerated JSON, 9054 took 0.30 s and 9600 took 0.04 s. Their 676
and 252 distinct nonempty rows respectively matched HermiT exactly.

## Performance follow-up

On a separate diagnostic run of 1270, interrupt the worker under GDB
at 48 s and every two seconds thereafter. All 12 samples follow the
consistency tableau trace. Ten include findAwake, of which six include
FState.refresh. Two include exec. Next inspect the cost of updating
nominal equivalence classes and the view on this large ABox.

Regenerating the [14 family inputs](2027-01-02-pending-nodes.md)
changed the JSON for all but 7532. Rerun the other 13 concurrently
under the same per-worker limits. All 13 matched HermiT with zero
unknowns, taking 72.44 to 89.64 s. The unchanged input for 7532 and
the same binary reached 1,088/1,925 before the 480 s cutoff.

Retest the [12 smaller inputs](2027-01-02-inverse-subset.md) together.
13581, 1445, 14684, 7584 and 11554 took 1.25, 1.67, 1.70, 1.55 and
9.86 s respectively. 13219 now reports inconsistency in 59.78 s.
6446 reports inconsistency in 167.27 s. All seven match HermiT.
6298 reached subsumption testing. It and the four remaining P1 cases
(12723, 15526, 9786 and 8273) hit the 180 s limit.
