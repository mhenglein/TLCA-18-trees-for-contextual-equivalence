# Independent review of numerical completeness

13 December 2026. [Proof revision 5ce355d](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/5ce355df1fa7d36d8e62038c9a9207e12e1e082a), [A006](../research/approaches/A006.md), [C017](../research/claims/C017.md), [C018](../research/claims/C018.md) and [C019](../research/claims/C019.md). Two independent read-only AI reviewers worked without the development history or earlier reviews. Neither wrote proof code. The integrator ran the checks.

## What the replay establishes

PASS. [Clean checkout](../results/indices.json), Python 3.12.5 and Lean 4.36.0 on macOS arm64. The 29 infrastructure tests passed. The proof build ran with warnings as errors. The [manifest](../verification/axioms.json) retains all 510 earlier entries and adds 228 exact axiom reports. The final [theorem](../verification/TLCA18.lean#L106) uses only `propext`, `Classical.choice` and `Quot.sound`. Lean’s checker and Nanoda accepted 5,444 declarations from the same export. No experiments were registered. The numerical argument quantifies over all stages. Testing a finite prefix would not prove the result.

The proof uses the pinned [Peng development](https://github.com/Galuisss/first-visit-trees-lean/tree/8f335ecae545302588613fbad64c0ca75cc20dc6), the local criteria of C007, the C011 constructions and the closed search term of C015. The theorem concerns finite pure terms and finite reachability for observation four. It gives no complexity bound for the other observations or for infinite targets. It concerns the two specific numberings and the explicit abstract laws, without claiming equivalence of particular codes across different libraries.

## Original sheet and paper before Lean

The first reader started from [Problem 18](https://tlca.di.unito.it/opltlca/problem18.pdf), the [new note](../output/pdf/indices.pdf) and the earlier mathematical arguments. They did not open Lean. They reconstructed the existential evidence for hitting, the return challenges, and the choice of either a join or a separating witness against every proposed opposite hit. They recovered both hardness arguments, using clocks for return and finite prefixes of levels for recovery. They accepted the single-application criterion, but asked for the binding proof, precise machine semantics and an explicit effective map.

The first draft compressed the proof that explosion cannot give the first false equality, the failed-search case under arbitrary β-reduction and the role of the finite-prefix witness. Page 4 now gives these details and links to [C011](../research/claims/C011.md#matching-lower-bound) and [C015](../research/claims/C015.md). Each level intersects finitely many proof systems over all terms. There is no finiteness assertion about the resulting relation. The witness for failure need never be computed.

The reader accepted the revision with the appendix on partial recursion, the index constructor, lifted exchange of indices and the context with closing binders. They requested three further clarifications. We distinguish a total scheme from the partial program it defines, give the two graph formulas and explain why the index decreases even under a binder. The integrator compared these edits with [Run](../verification/SingleSearch.lean#L9), [normal₂ and normal₃](../verification/NormalForms.lean#L45) and [binder](../verification/TermCodes.lean#L110). No outstanding mathematical objection.

## Source and Lean

A separate reader compared the original question and the new source with C011 and C015. The first reading covered the proofs at 85e3e73. The reader checked zero or more ordinary β-steps, open inputs, named capture including the [shadowing example](../verification/TLCA18.lean#L72), the exact run simulator, both directions of [universality](../verification/SingleSearch.lean#L101), parameter insertion including removal of the search counter, both hierarchy bounds, the lower-bound promises, totality and the distinct pure PR numbering. They found no counterexample.

Two qualifications prompted [issue 28](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/28). The graph definition had not been identified with the closure rules for partial recursion. Also the program output theorem left the equivalent PR membership predicate implicit. The same independent reader then reviewed [Kleene.lean](../verification/Kleene.lean) at 0878b0f. They verified the partial recursion histories, strict minimization, finite certificates, simulation of first success, equality of both completeness predicates and [explicit membership](../verification/Kleene.lean#L296). Both objections are resolved. The final wrapper at 5ce355d uses [eq₃](../verification/Kleene.lean#L283) and the earlier index theorem. The integrator checked that it discharges the exact statement with ordinary β-paths.

The original sheet leaves some binding conventions implicit. The formal claim uses the [documented capturing convention](../sources/README.md) throughout. Classical partial recursion here means the paired unary closure rules in the appendix. No property of another interpreter or programming language is assumed. The separate result for all five observations is Peng’s.

## Decision

Accepted for the stated definitions and quantifiers. The integrator inspected all five rendered pages, checked all 50 PDF links including 44 pinned Lean targets, and checked the proof files against the clean receipt. The failed stack-machine route in [A006](../research/approaches/A006.md) has no part in the proof. The final remote revision and check links are recorded on [issue 23](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/23).
