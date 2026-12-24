# Lower bounds for optimal single-root ROBDD ordering

Use ordinary reduced ordered binary decision diagrams with an explicit DAG, one root and no complemented edges. Count distinct reachable nonterminal nodes. Let `n` be the number of essential Boolean tests. The optimizer returns a permutation minimizing the node count. The decision version asks whether the minimum is at most a supplied budget.

**The exact base-two question remains unresolved.** The bounds below concern time, with no space restriction. They allow an algorithm using `2^n` times polynomial work and polynomial space. The [existing subset algorithm](../compiler/lean/HandlerSCTDPBound.lean) has at most `2^n` cache misses but can retain exponentially many entries. The [previous lower bound](verification.md#optimal-variable-ordering) for reading an array of roots does not apply here.

## What Lean checks

| Claim | Checked in Lean | Remaining input to the theorem |
| --- | --- | --- |
| No deterministic subexponential-time optimal ordering on all one-root inputs with at most `14n` nodes | [SAT to MaxCut](../compiler/lean/HandlerSCTSingleGraph.lean), [diagram budget and size](../compiler/lean/HandlerSCTSingleBound.lean), [time transfer](../compiler/lean/HandlerSCTSingleTime.lean) and [returning an order](../compiler/lean/HandlerSCTSingleOrder.lean) | SETH, the published sparsification and single-output MaxCut constructions, and polynomial implementations on the chosen encodings |
| No fixed improvement below base two that works for every polynomial node bound | [Concrete selector and SAT equivalence](../compiler/lean/HandlerSCTSelectInstance.lean), [graph and test bounds](../compiler/lean/HandlerSCTSelectStore.lean), [stack producer and time transfer](../compiler/lean/HandlerSCTSelectGraph.lean) | Deterministic SETH in the stated machine model |

For the second result, [`Selector.graphTime`](#the-stack-program) supplies the polynomial-time program required by the reduction. The two results use different reductions and have different hypotheses.

### Machine model

[`SingleTime`](../compiler/lean/HandlerSCTSingleTime.lean) defines deterministic programs with finitely many bit stacks, a step-counting execution relation, and a batch convention for taking the OR of a list of separately encoded queries. The batch accounts for producing, scanning and processing the list. Lean proves that the result and time are unique, and composes the time bounds. The intended encodings are ordinary, length-delimited CNF formulas and explicit DAGs with indexed children and densely numbered tests. Polynomial factors include the encoded length. The second proof fixes concrete encoders. No space claim is part of this model.

The [Strong Exponential Time Hypothesis](https://www.mpi-inf.mpg.de/fileadmin/inf/d1/teaching/summer19/finegrained/lec2.pdf) is used in its deterministic form. For each integer `d ≥ 2`, there is a clause width `k` for which SAT on `N` variables lacks an algorithm running in `2^floor((d−1)N/d)` times a polynomial. These rates approach base two. The first proof uses only `d = 2`.

For the first result a solver returning an optimal order also decides a threshold query. The input order costs `M`, so the winning order costs at most `M`. [Capping the computed price at M](../compiler/lean/HandlerSCTSingleTarget.lean) preserves the comparison, including when the budget equals `M`. [The pairing program](../compiler/lean/HandlerSCTSingleOrder.lean) saves the encoded input and passes it to the checker with the returned permutation. It adds exactly `19 · inputBits + 8` steps. The checker is assumed to have a polynomial bit implementation. The [cofactor resource bounds](../compiler/lean/HandlerSCTOrderOracle.lean) explain why this is reasonable on indexed DAGs. Each residual is a restriction of the input in its original order. With the budget cap, the frontier contains only polynomially many residuals. Shared nodes can be indexed by test and child identifiers.

## Linear-size inputs via MaxCut

1. Apply [Impagliazzo, Paturi and Zane, Corollary 1](https://courses.cs.washington.edu/courses/cse599i/24sp/papers/ImpagliazzoPaturiZane_2001_jcss.pdf#page=12) to a width-`k` CNF. The `Sparsify` hypothesis allows polynomial overhead times `2^floor(N/4)`, including output, and at most `b(N+1)` clauses per resulting formula for some constant `b`. A smaller sparsification exponent absorbs overhead.
2. [`SingleSAT.encode_iff`](../compiler/lean/HandlerSCTSingleSAT.lean) transforms a formula with `m` clauses into at most `c = (k+1)m` not-all-equal triples. The reference colour fixes the meaning of false. An auxiliary variable records each distinct clause suffix. The forward proof uses the suffix OR, and the reverse proof shows that an entirely false clause would violate its required terminal triple.
3. [`SingleCut`](../compiler/lean/HandlerSCTSingleGraph.lean) gives each triple a triangle of occurrence vertices plus a square per occurrence. In an alternating square, the vertex opposite the variable has the same colour and an adjacent vertex has the opposite colour. This handles either sign and repeated literals without parallel edges. Each triangle cuts at most two edges, and each square at most four. Another 84 triangles ensure a nonbipartite graph with at least 250 edges. For exactly `c` triples the graph has `e = 15c+252` edges and reaches `14c+168` cut edges exactly when the formula is satisfiable. Lean checks simplicity, minimum degree two and nonbipartiteness.
4. Use [Sieling, sections 3, 5 and 5.5](https://eccc.weizmann.ac.il/report/1998/001/revision/1/download/#page=1). For a graph on `v` vertices with `e` edges the construction has starting size `D = 440e−v−81` and minimum `D−MaxCut`. It uses at most `64e+1` tests. The `32e` variables in its r block are essential by the restriction at `t = 1`. Consequently `D ≤ 14n`. [`SingleBound.Diagram`](../compiler/lean/HandlerSCTSingleBound.lean) asks for the two directions of the cost comparison and these size bounds. It separates the external construction from the Lean proof that the threshold `D−(14c+168)` is correct.
5. The number of tests is at most `960(k+1)m + 16129`. Set `F = 960(k+1)b + 16129`. If this problem admitted time `2^floor(n/(4F))` times a polynomial, a sparsified query would take at most `2^floor((N+1)/4)` times a polynomial. Combining this with the batch budget contradicts the SETH instance at `d = 2`. Thus [`no_subexponential_optimizer`](../compiler/lean/HandlerSCTSingleBound.lean) rules out subexponential time even with linear-size inputs under the stated hypotheses. The factor `F` prevents this route from giving a base-two bound.

## A reduction with logarithmic overhead

The rest of this note gives a separate argument. For fixed width `k`, the goal is a single compact diagram on `N + O_k(log(N+2))` tests whose minimum price encodes a bounded-width SAT instance. The constants are large. This construction is for the lower bound and is not used by the risp compiler.

### Recover SAT from a comparison

[The marking step](../compiler/lean/HandlerSCTSelectFlag.lean) adds a fresh variable at index zero and shifts the source indices by one. For every clause C it outputs two clauses, C ∨ flag and C ∨ flag ∨ flag. It also outputs the unit clause ¬flag. With the flag set, exactly one clause fails. With it clear, the failure count is twice the original count. Consequently **every** optimum clears the flag exactly when the source is satisfiable. The construction handles empty formulas, empty clauses and repeated literals.

The two copies differ as lists. This matters when normalizing duplicate clauses. [The preprocessing program](../compiler/lean/HandlerSCTSelectBitsDedup.lean) takes at most `24L² + 172L + 13` stack steps for an input of L bits. It preserves the original ordering of retained clauses and emits the marked formula. In the pair construction below, N and k refer to the variables and width **after** marking, adding one variable and at most two literals per clause.

### SAT as a sum of actual two-root prices

A CNF formula uses N densely numbered Boolean variables. Treat repeated literal occurrences as separate factors in a product. Let m be the number of clauses. Deduplication bounds the original clause count at width k by (2N+1)^k, since each list can be padded to length k with a distinct end symbol. Marking at most doubles that count and adds one. Add a pivot test p to the N variable tests vᵢ. An order represents the assignment aᵢ = 1 iff vᵢ precedes p. Placing true variables before p and false ones after p realizes every assignment.

For a clause with positive occurrence list P and negative occurrence list D, its unsatisfied indicator is

    ∏_{i∈D} aᵢ · ∏_{i∈P}(1−aᵢ)
      = ∑_{U⊆P} (−1)^|U| · ∏_{i∈D∪U} aᵢ.

The constant term is 1 exactly when D is empty. Write C₀ for the sum of all constant terms. Subset choices in P count positions. Every positive integer power of a Boolean value equals the original value, so erase repeated variables in each monomial. For each nonempty set S of variables occurring in the union of D and U, put T = {p} ∪ {vᵢ | i ∈ S}. Its monomial equals [p is last in T]. The indicator refers only to the relative order on T.

For a negative coefficient, request one reward term −[p is last in T]. For a positive coefficient, add one to the constant and request each of the |T|−1 reward terms −[v is last in T] for v ∈ T ∖ {p}. This substitution is exact because exactly one member of T is last. Let C be C₀ plus the number of positive nonconstant terms, and index all requested pairs by g = 1,…,G, where the g-th pair is (T_g,w_g), w_g ∈ T_g. Multiplicity is retained. Writing V for the number of violated clauses gives

    V = C − ∑_g [w_g is last in T_g].

Here G ≤ k·2^k m, C ≤ 2^k m and 2 ≤ |T_g| ≤ k+1. Put D₀ = ∑_g (|T_g|+1).

### Sharing a forest without losing the price gap

[The pivot compiler](../compiler/lean/HandlerSCTSinglePivot.lean) produces an offset C−D₀. [The pair price theorem](../compiler/lean/HandlerSCTSinglePair.lean) proves that each request costs |T_g|+1 minus its reward using the actual cofactor semantics. Thus the sum over separately priced pairs plus the offset is V. The next task is to share roots in one forest while preserving this minimum.

[The tagged construction](../compiler/lean/HandlerSCTSelectTag.lean) chooses b so L = 2^b is the first power of two strictly greater than

    G + 2((k+2)G + 1) + |C−D₀|.

Assign one distinct full b-bit tag to each of the G requests and reserve W = L−G tags. With h_t denoting the minterm for tag t, include three kinds of roots.

* [All nonempty partial signed tag words](../compiler/lean/HandlerSCTSelectTagBank.lean). At each coordinate choose absent, positive or negative. These functions are closed under nonconstant restriction.
* For every reserved t and every data test v, include h_t ∧ v.
* For a request (T,w) with tag t, include h_t ∧ ∧_{v∈T} v and h_t ∧ w.

The first group has at most 3^b roots. Its nonconstant cofactors are already present. In a data-first order the tag-only charge and the (N+1)W reserved roots give a fixed baseline. Data decisions for distinct full tags cannot coincide. Within a pair the singleton shares a decision precisely when w is last. Hence a data-first order attains the baseline plus the sum of pair costs.

If any data test v follows the first tag, restricting that tag in the reserved roots for v introduces at least W/2 distinct extra functions. At most two full tags give each restricted word. These functions are independent of the removed tag and still depend on v. They were absent from the baseline. This extra cost exceeds the entire possible sum of pair costs. The construction proves both price inequalities and tracks the relative order of pivot and flag. It also bounds the number of roots and the sizes of the trees before sharing.

## Compressing the forest to one root

Let M be the number of distinct decision nodes in the tagged forest in storage order and r its number of roots. Add a common enable bit z. Gating every root by z supplies a shared all-false assignment. [The enable-bit proof](../compiler/lean/HandlerSCTSelectEnable.lean) shows that placing z last costs one additional decision. For any order, setting z to true recovers the old forest in the induced order and at least one essential z decision must be counted separately.

### Choosing a binary code

[The code construction](../compiler/lean/HandlerSCTSelectCode.lean) sets

    δ = floor(log₂(M+r+1)) + 7
    H = 8192δ,  K = 256δ,  q = 2δ+4.

It enumerates binary seeds in a deterministic order. The systematic code appends H−K check bits to each K-bit message. A check bit is the dot product of the message with a shifted window of the seed. A counting argument proves that some seed gives distance greater than H/3 and dual distance greater than 4δ. Both the search and the projection lemmas are formalized. The number of seed and message trials is at most 2·(128(M+r+1))^16384. These constants make the construction unsuitable as a practical optimizer.

The guard accepts exactly the codewords. [The existing subset optimizer](../compiler/lean/HandlerSCTSelectChoose.lean) first finds a minimum guard order of cost A. In this order call the first H−δ−1 tests the core, the next one j, and the last δ the address. [The bridge](../compiler/lean/HandlerSCTSelectBridge.lean) proves three facts for this choice of coordinates.

1. Any values on at most q core bits, j and the address extend to a codeword.
2. Knowing all but at most q core bits identifies at most one word.
3. At most eight words agree with any fixed assignment to at least half the core. The proof bounds the sum of pairwise Hamming distances on the remaining coordinates.

### The single function

[The address table](../compiler/lean/HandlerSCTSelectLoad.lean) stores two copies of the gated root list and pads the rest with false. A single address suffices to expose each root in the proof. [The output function](../compiler/lean/HandlerSCTSelectFunction.lean) accepts a full codeword. Otherwise, if the core matches a word c, c has marker one and the input marker is zero, return the gated root at **c’s** address. All other inputs return false. Only one polarity of the mismatch can expose a root.

[The executable constructor](../compiler/lean/HandlerSCTSelectRoot.lean) expands a prefix containing z, the old forest tags and the selector tests in storage order. At its leaves it emits a constant or a restriction of an original root. It never expands the remaining data variables into a truth table. The stored selector order can differ from the optimizing order. [The storage proof](../compiler/lean/HandlerSCTSelectStore.lean) checks the variable names, ordering, compactness and logarithmic test overhead.

### Costs in every order

[The layer theorem](../compiler/lean/HandlerSCTSelectLayer.lean) identifies the executable price with the number of distinct residual functions that depend on the next test, summed over the order. This handles skipped tests and sharing across roots.

[Placement](../compiler/lean/HandlerSCTSelectPlace.lean) takes the optimal guard order followed by the candidate forest order and z. Until the marker, equal guard residuals give equal output residuals. After the marker, the mismatch branch is independent of all remaining address bits. Any active address residual is therefore a guard residual. The remaining nonconstant rows are gated data rows. This gives an upper bound of A+1 plus the candidate forest cost.

[Projection](../compiler/lean/HandlerSCTSelectOrder.lean) sets z to false to recover a guard charge of at least A in any selector order. Write P and R for the tested and untested core variables just before the first data test, counting z among the data.

* **Early.** If fewer than q core bits have been tested, continue until exactly q have been tested and consider the next core test. [Row separation](../compiler/lean/HandlerSCTSelectEarly.lean) uses code completions to distinguish assignments on the preceding selectors. For each assignment on the q tested core bits, the data test already consumed has two settings that give distinct residuals at the zero marker. This supplies at least 2^q additional decisions above the guard charge.
* **Middle.** If both sides have at least q bits, choose q coordinates on the smaller side. [The middle proof](../compiler/lean/HandlerSCTSelectMiddle.lean) extends all 2^q assignments to words with marker one and the same address exposing the first data test. Equal residuals imply that crossing their core prefixes and suffixes still gives the core of a word. Fixing the larger side of one representative therefore leaves at most eight possible assignments in its class. The first data layer alone costs at least 2^q/8.
* **Late.** Once at most q untested core bits remain, a fixed prefix permits at most one word. [The projection proof](../compiler/lean/HandlerSCTSelectProject.lean) shows that all nonconstant data images of any one node coincide, even if the node is reached by different prefixes. Restricting selectors recovers each gated root, so the original data layers pay at least the shared gated cost. Removing z leaves a subsequence of the original order.

The parameters ensure 2^q > 8(M+1). The first two penalties exceed the price of placing the whole forest in storage order after the optimal guard. [The wrapper](../compiler/lean/HandlerSCTSelectWrap.lean) proves that optimal orders project to optimal forest orders and retain the pivot comparison. [The reduction theorem](../compiler/lean/HandlerSCTSelectInstance.lean) checks that pivot before flag is equivalent to satisfiability for every optimum.

## The stack program

The [CNF representation](../compiler/lean/HandlerSCTSelectSATBits.lean) uses length-delimited lists and signed unary indices. The [DAG representation](../compiler/lean/HandlerSCTSelectBits.lean) stores one support table, a budget, a root ID and one row per reachable decision. The budget is zero and unused for optimization. IDs zero and one are terminals. The encoder uses deterministic left-first depth-first postorder. Lean proves that every child ID precedes its parent, sharing is preserved and decoding recovers the diagram, tests and budget. For m decision nodes and n tests, the reference traversal takes at most 2m+1 table lookups and traversal plus indexing takes at most (n+4m+2)m comparisons.

The full bit-string function is `Selector.reduceBits k`. Its graph stage `Selector.graphBits k` takes the marked CNF and emits the DAG. [`Selector.bit_reduction`](../compiler/lean/HandlerSCTSelectEncoding.lean) connects the raw input, the decoded graph, every optimal order and the stack program reading the answer. The following guarantees hold without a machine hypothesis.

| Theorem | Guarantee |
| --- | --- |
| [`Selector.solves`](../compiler/lean/HandlerSCTSelectInstance.lean) | Every optimal permutation answers the original SAT instance by a single comparison. |
| [`Selector.compact`](../compiler/lean/HandlerSCTSelectStore.lean) | For fixed original width k there are constants c and d. The query has at most N+c·floor(log₂(N+2)) tests and at most (n+2)^d nodes. |
| [`Selector.bit_length`](../compiler/lean/HandlerSCTSelectInstance.lean) | The raw encoded query has polynomial length in the original arity N. |
| [`Selector.Work.aggregate_bound`](../compiler/lean/HandlerSCTSelectWork.lean) | A polynomial bounds the stated counts of seed trials, table entries, guard assignments, subset visits and prefix assignments. |
| [`Selector.tree_size` and `table_bound`](../compiler/lean/HandlerSCTSelectEncoding.lean) | Even the unshared output tree has polynomial size. A polynomial bounds the cost measure charging a full structural scan per table comparison plus one per emitted bit. |
| [`DedupMachine.prepare_run`](../compiler/lean/HandlerSCTSelectBitsDedup.lean) and [`SelectFlag.read_order`](../compiler/lean/HandlerSCTSelectFlag.lean) | Actual finite stack programs normalize and mark the input, and read the answer from the encoded order. The reader takes at most 8L+11 steps for L output bits. |

[`Selector.graphTime`](../compiler/lean/HandlerSCTSelectGraph.lean) proves [`Selector.GraphTime`](../compiler/lean/HandlerSCTSelectEncoding.lean). For every width k there is one finite stack program and one polynomial. On the encoding of `boost f.eraseDups` the program halts with exactly `Selector.encode h` on stack zero and all other stacks empty. The width proof is a promise about the input. The machine receives only bits.

1. [Parsing](../compiler/lean/HandlerSCTSelectParse.lean), [clause compilation](../compiler/lean/HandlerSCTSelectBlocks.lean) and [tagging](../compiler/lean/HandlerSCTSelectForest.lean) construct the marked forest. Trees are stored as postfix lists of leaf values and test names. [Equality of two such lists](../compiler/lean/HandlerSCTSelectTree.lean) implies equality of reduced trees even though stamps are omitted.
2. The program counts shared nodes, [searches the code seeds](../compiler/lean/HandlerSCTSelectSeed.lean) and [optimizes the guard](../compiler/lean/HandlerSCTSelectStages.lean). A [list-based dynamic program](../compiler/lean/HandlerSCTSelectBellman.lean) yields the same order, including ties. The selector width grows logarithmically, so the exponential tables at this step are polynomial in the input size.
3. For each prefix assignment the program [selects a root](../compiler/lean/HandlerSCTSelectAttach.lean), [restricts it](../compiler/lean/HandlerSCTSelectFix.lean) and [merges adjacent entries](../compiler/lean/HandlerSCTSelectExpand.lean) from the last test to the first. Prefix assignments include both the old tags and the new pins.
4. [The postfix traversal](../compiler/lean/HandlerSCTSelectTraverse.lean) may revisit a shared subtree. It records each decision only once, in the reference traversal’s exact order. [The emitter](../compiler/lean/HandlerSCTSelectEmit.lean) writes the indexed rows, support table, bound and root ID.

[Stack composition](../compiler/lean/HandlerSCTSelectProgram.lean) and [list loops](../compiler/lean/HandlerSCTSelectLists.lean) account for the steps of these programs in `SingleTime.Exec`. The loop proofs bound intermediate stack sizes even when the final result is small. The programs are witnesses in Lean existence proofs. The construction has very large polynomial degrees and is intended for the lower bound.

[`Selector.encoderTime` and `Selector.compact_order`](../compiler/lean/HandlerSCTSelectGraph.lean) compose the graph program with normalization and the order reader. **The only complexity hypothesis is deterministic SETH.** For each integer d ≥ 2 there is a degree j for which no deterministic optimizer on all such inputs bounded by (n+2)^j runs in 2^floor((d−1)n/d) times a polynomial. The degree can depend on d. [The exponent transfer](../compiler/lean/HandlerSCTSingleTight.lean) absorbs the logarithmic test overhead in a polynomial factor. The statement leaves base two with polynomial space open.

[`Selector.compact_order_base`](../compiler/lean/HandlerSCTSelectGraph.lean) also gives the bound for every rational base a/b below two. Lean represents the time bound exactly as `t · b^n ≤ poly(input size) · a^n`. It proves that for d = a+2, the exponential factor is bounded by twice the corresponding integer rate. The regression instantiates the theorem at 1.99. For a real base below two, choose a rational between that base and two. Any optimizer at the smaller base would also meet the larger bound. This last density argument is external to Lean.

## Reproduction

```sh
lake build HandlerSCT HandlerSCTWeighted HandlerSCTBarrier HandlerSCTProbe HandlerSCTOrderOracle \
  HandlerSCTSingleCompose HandlerSCTSingleBound HandlerSCTSelectGraph HandlerSCTSelectWork \
  HandlerGroupRead HandlerSCTSymbolicFamily HandlerSCTCompression HandlerSCTInterleaved
lake env lean tools/verify/artifact/HandlerSCTTests.lean
```

The [regressions](../tools/verify/artifact/HandlerSCTTests.lean) check the theorem types, agreement of the two traversals on a shared child, all 32 assignments of a two-word selector, a DAG round trip, rejection of an oversized clause, the flag score, a generated tag bank, pair prices and all 120 permutations of a separate five-test fixture. The two-word fixture tests the wiring. The large code family is covered by the proofs.
