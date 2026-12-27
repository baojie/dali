# GPUs, vectorization and caching for a Lean tableau reasoner: literature and what it means for Dali

Date: 2026-12-25. Status: a survey from web searches, read as titles, abstracts and snippets. A claim marked
"(snippet)" was not checked against the full paper. Nothing here has been implemented yet unless a later section says so.
It extends the roadmap item "GPU assessment" and the profile in `docs/2026-12-25-profile-ore.md`.

## 1. What the profile says Dali needs

After v0.39.0 the time on the ORE samples is spread over list scans on node labels, a check of every axiom
against the labels of a graph, models checked by `Graph.check`, and allocation. None of it is dense arithmetic. A GPU
helps when many threads run the same short program on regular data. So the question is which part of Dali can be put
in that shape, and which gain comes cheaper on the CPU.

## 2. Lean and the GPU

| Source | What it is | Use for Dali |
|---|---|---|
| [Hesper](https://github.com/Verilean/hesper) | Lean 4 framework for WebGPU shaders (Metal, Vulkan, D3D12) and CUDA PTX, written in Lean, with ML inference demos | the shader code is generated from Lean, but the host side is a C++ library (Dawn); aimed at neural nets |
| [lean-wgpu](https://github.com/Kiiyya/lean-wgpu) | experimental WebGPU bindings on wgpu-native | shows the FFI shape: opaque external objects holding device buffers |
| [cLean](https://riyazahuja.com/assets/clean_writeup.pdf) | a DSL for GPU kernels in Lean 4, translated to CUDA C++, kernels also usable as mathematical objects in Lean | the closest to "a kernel whose meaning is a Lean function" |
| [kim-em/asm_extern, lean-ffi-proofs](https://github.com/kim-em/asm_extern) | a model of Lean object layout (ByteArray, FloatArray, String) for proving facts about extern code (snippet) | would be needed to put an extern kernel in the proved base; none of Dali needs this if the GPU stays untrusted |
| Lean runtime | `Array Bool` and `Array UInt64` hold boxed values; `ByteArray` and `FloatArray` are unboxed, with `uget` and `uset` on bytes only (no 64-bit access in the 4.37 library); `Nat` is a GMP number with word-level `&&&`, `|||` and shifts in C; `Task.spawn` and `IO.asTask` run on a thread pool | the cheap vectorization in Lean today is bytes and `Nat` bitsets, not SIMD |

None of these runs a reasoner. All of them put the GPU code in the trusted base, or leave it unproved.

## 3. GPU work close to a tableau

- **GPU SAT.** [CUD@SAT](https://users.dimi.uniud.it/~agostino.dovier/PAPERS/CUDAatSAT_JETAI_DRAFT.pdf) moves unit propagation to the
  GPU and reports about an order of magnitude over the host; its watched-literal variant had negligible speedup (snippet).
  A 2021 clause-sharing paper notes that CDCL per GPU thread has non-uniform decision paths and heavy memory use
  ([Leveraging GPUs for Effective Clause Sharing](https://www.cs.toronto.edu/~meel/Papers/sat21-psm.pdf), snippet).
  ParaFROST runs the inprocessing (simplification) on the GPU, reports about 11 times on that part, and keeps
  the search on the CPU; its DRAT proofs are checked on the CPU
  ([Certified SAT solving with GPU accelerated inprocessing](https://cca.informatik.uni-freiburg.de/papers/OsamaWijsBiere-FMSD23.pdf), snippet).
  Lesson: the GPU takes regular batch work around the search, not the branching.
- **GPU Datalog.** [GPUlog](https://arxiv.org/html/2311.02206v4) evaluates Datalog with joins on a hash-indexed sorted array and
  reports up to 45 times over Soufflé on an H100 (snippet); a multi-node follow-up reports 7 times over GPUlog
  ([Multi-Node Multi-GPU Datalog](https://dl.acm.org/doi/pdf/10.1145/3721145.3730431), snippet). Transitive closure is the benchmark.
- **Boolean matrices.** [Boolean Matrix Logic Programming on the GPU](https://arxiv.org/html/2408.10369) computes transitive closure by repeated
  Boolean squaring. The H-BRICK paper ([MDPI](https://www.mdpi.com/2227-7390/14/23/4325), snippet) uses a word-parallel Warshall kernel for small
  relations and Four Russians multiplication for large ones.
- **GPU RDFS and rule reasoning.** A 2013 workshop paper applies ρdf rules on a GPU
  ([Rule-based Reasoning on Massively Parallel Hardware](https://ceur-ws.org/Vol-1046/SSWS2013_paper3.pdf), snippet) and TripleID-Q does RDFS entailment on a GPU for
  queries (snippet). I found no GPU reasoner for OWL EL or for a description logic tableau; the searches for it returned nothing relevant.

- **GPU branch and bound and backtracking.** Work on exhaustive tree search (knapsack, flow-shop, N-queens style problems) keeps the
  frontier of open nodes in a GPU-resident structure and gets its gain from bounding or expanding many nodes in one kernel.
  Naive one-thread-per-subtree search suffers from irregular tree shapes and warp divergence; the remedies are
  an integer-vector-matrix (IVM) encoding of the stack, work stealing between thread blocks, and a periodic rebalancing on the host.
  Reported speedups are over a single CPU core and depend on how uniform the nodes are (search snippets; I did not read the papers
  and kept no links, so treat the figures as unchecked).
- **GPU constraint programming and game-tree search.** Turbo (a constraint solver whose propagators run on the GPU) and GPU alpha-beta and
  Monte Carlo tree search follow the same pattern: the GPU does many small, similar evaluations (propagation, playouts) and the host keeps the
  tree. Playouts are independent, which is why MCTS fits; alpha-beta needs shared bounds and fits worse.
- **Hybrid SAT.** TurboSAT, GaloisSAT, ParaFROST and GPUShareSat put local search, inprocessing or clause sharing on the GPU and keep CDCL on the CPU;
  HordeSat is the CPU portfolio counterpart. Again the GPU is a helper to an untrusted search whose answer is checked afterwards.

What carries over to a tableau: the branching itself does not move to a GPU, because a node of a tableau is a large, pointer-heavy graph with
data-dependent rules, the opposite of a uniform node. What could carry over is (a) a batch of independent
satisfiability tests, each a separate search (the parallel-classification pattern of §4, with a GPU only if the test is a fixed-size kernel),
(b) a GPU worker that proposes candidate models or orderings while the CPU search and the checker stay as they are. Neither is a result
in the literature for description logics; both are conjectures, listed in §6 only as extensions of items 4 and 5.

## 4. Parallel description logic reasoners (CPU)

- [ELK](https://www.uni-ulm.de/fileadmin/website_uni_ulm/iui.inst.090/Publikationen/2011/KazKroSim11Concurrent_ISWC.pdf): consequence-based saturation with
  derived axioms assigned to contexts that can be processed independently, lock-free structures and compare-and-swap; about 2.6 times on SNOMED CT on four
  cores (snippet).
- [Konclude](https://github.com/konclude/Konclude): a parallel tableau reasoner for SROIQV(D).
- [Wu and Haarslev, a parallel reasoner for ALC](https://ceur-ws.org/Vol-846/paper_33.pdf), and
  [parallel classification frameworks](https://arxiv.org/pdf/1906.07749) (snippet): the tests of a classification are independent
  enough to share among workers.
- [Hypertableau](https://mlanthology.org/jair/2009/motik2009jair-hypertableau/) (HermiT): fewer nondeterministic choices, the algorithmic route to fewer branches.

## 5. Checking a result found elsewhere

[ParaFROST](https://cca.informatik.uni-freiburg.de/papers/OsamaWijsBiere-FMSD23.pdf) and the parallel LRAT checkers
([tenet-sat](https://github.com/keithadler/tenet-sat), a README claim, 4 to 19 times) keep the untrusted search and the checking apart, as Dali does with `exec` and `Graph.check`.
I found no GPU proof checker. Dali's two certificates are cheap for a CPU: a model check is a few passes over small tables.

## 6. What this means for Dali, ranked

1. **Several cores before a GPU.** The satisfiability and subsumption tests of `classifyCore` are independent
   questions on one immutable `KB`, and the answers are certified afterwards, so a wrong or reordered answer
   cannot make a result unsound. ELK, Konclude and the parallel classification papers all start here. Lean has `Task.spawn`;
   the machine used for the profiling has 128 cores. The costs to watch: objects shared between tasks are
   marked multi-threaded and get atomic reference counts (slower everywhere), and the model list and candidate table
   that the tests update would have to be merged between batches. Expected gain: the share of time spent in the tests,
   divided by the number of workers, minus those costs.
2. **Bytes and `Nat` bitsets for the n-by-n tables.** `refine` (18% of EL 9612) and the `sub` rows work on `Array Bool`
   of n entries per name, one pointer each. A `ByteArray` row is 8 times smaller and an AND over 8 bits is one
   byte operation; a `Nat` row does the AND of 64 names in one machine word, but a single bit test on a big `Nat` allocates, and the test
   loop in step 2 of `classifyCore` does n squared of them. A mixed form (bit rows for the bulk AND, a bit array for single tests)
   is possible. Expected gain: most of the 18% of `refine`, and less memory (n squared bytes of pointers become bits).
3. **Concept ids and label bitmaps.** Names already have ids (v0.30). Giving every concept an id (hash consing) makes
   `L.contains e` a bit test on the node's label bitmap, which also removes the deep `Concept` equality (23% self time on DL 13762) and
   makes the label of a node a row of a node-by-concept bit matrix. That matrix is the layout both a SIMD loop and a GPU kernel
   need. It touches `View`, which kernel proofs evaluate, so it needs the plain/`@[csimp]` split used in v0.32 to v0.39.
4. **A GPU for what is already a matrix.** Model checking evaluates a concept to a vector over the nodes and `∃r.C` is
   adjacency times vector, an exact fit for a Boolean sparse matrix-vector product. For the ORE samples a model has at most some
   thousands of nodes and one check takes microseconds, so the transfer to a GPU costs more than the check. It could matter only for
   models of millions of nodes (large ABoxes), or if many models are checked as one batch (one kernel over all candidate models of a classification).
5. **EL classification as Datalog on a GPU.** The EL completion rules are Datalog rules over subclass and existential
   relations, and GPU Datalog engines report large speedups on transitive closure and joins. That is the one route in the
   literature that fits. In Dali it could only be an oracle: a derived subsumption still needs a proof for the checker
   ([The Shape of EL Proofs](https://arxiv.org/html/2507.21851) discusses EL proof calculi, snippet), and a pair not derived still needs a counter-model.
   It would serve to order and prune the tests (pairs outside the closure need a model, pairs inside need a proof). The
   gain is in EL classification only, where ELK already does the whole job in seconds.
6. **Caching.** Three of the profile's costs repeat work between calls on nearly the same input: the check of all
   axioms against a graph (`relevantSet`), the label scans of a node that changed by one concept, and the model checks of related
   graphs. An index of the axioms by the atom on their left side, and a label set per node kept next to the label list,
   are both designs that need a proof of agreement with the plain version.

## 7. Order of work

Items 1 and 2 need no new trusted code and are measurable on the 14 profiled ontologies; they come first. Item 3 is the
step that prepares a GPU, and is also a gain by itself. Items 4 and 5 stay on paper until a workload exists that is large enough to
need them (a million-node model, or an EL ontology that ELK takes minutes on).

## 8. First measurement: items 1 and 2

Item 1, tried on the satisfiability phase of `classifyCore` (the tests of each name, in batches of 32 on `Task.spawn`;
a name that the earlier ones of its batch make known is skipped, so the models found are the same as in a sequential
run). Against v0.39.0, on a machine with 128 cores:

| Ontology | wall, sequential | wall, batches | user CPU, sequential | user CPU, batches |
|---|---|---|---|---|
| EL 9612 | 7.9 s | 8.5 s | 7.7 s | 45.4 s |
| EL 15793 | 8.4 s | 9.5 s | 8.1 s | 31.9 s |
| EL 2129 | 6.8 s | 5.1 s | 6.8 s | 37.3 s |
| EL 8864 | 17.1 s | 12.5 s | 16.9 s | 88.1 s |
| DL 15944 | 4.4 s | 6.9 s | 4.4 s | 50.9 s |

Not kept. The phase is a small part of most runs, and once the knowledge base is shared between threads its objects
use atomic reference counts, which slows the sequential rest too; the user time of five to ten times the sequential run is
a cost that a shared machine should not pay for a gain on two of five ontologies. A parallel version has to avoid the second effect (each worker
with its own copy of the knowledge base, or tests run in separate processes) and to cover the subsumption phase,
where most of the tests are; that is a larger change than a batch loop.
