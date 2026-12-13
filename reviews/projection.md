# Review of the projection theorem and degree exclusion

13 December 2026 · [Issue 70](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/70) · [Proof revision](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/fde7f862928ac19a1add2e0fae9e87e35dbf7f94) · [Article](../paper/projection.tex)

These are internal AI readings. There has been no external peer review.

## Scope and falsification

The theorem keeps the arbitrary finite inputs and capturing contexts of [item 4](https://tlca.di.unito.it/opltlca/problem18.pdf). The first-visit theorem and finite semantics are Peng's. The necessary condition concerns a specific representative, disagreement. The degree consequence uses complement closure of adaptive decisions.

- At X containing just I I, Ω (I I) succeeds while Ω I fails. A proof replacing full reduction by arbitrary fixed reducts would fail this test. The argument uses the weak head run, with the original argument passed to W.
- The empty list gives success for Ω for every X. A missing list never succeeds on a divergent term under any substitution. A nonempty list can have the same everywhere-false profile. The positive enumeration requires a successful substitution or a passive failure before cancellation matters.
- When an oracle computation requires positions outside a finite word, the word certifies nothing about that computation. The disjoint cover can fix one finite prefix nonuniformly. The jump construction of the actual branch decides positive and negative bits from a bounded number of stages, with no computable bound on the lengths of those stages required.

## Replay

The [receipt](../results/projection.json) records the clean checkout at fde7f86. All 119 proof and checker file hashes matched the combined tree. All 29 repository tests passed. Lean 4.36.0 and Nanoda accepted 7,023 declarations. The 1,445 audited axiom lists matched exactly. The formal and infrastructure checks passed. No experiments were registered. No bounded search is used as a proof of completeness.

## Independent paper reading and revisions

A fresh reader used just the sheet and the first manuscript, without opening Lean or earlier reviews. They reconstructed the projection and the generic argument, but judged the semantic and complexity steps too compressed for an independent proof. The [revision](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/6e4e819a49e8cc0e94c54c197ed30ad6ddc76a82) responds as follows.

1. Lemma 1.2 now gives the exact finite spine, the empty case and the argument from finite targets. The identification with strongly convergent reduction uses Peng and Czajka as in [C002](../research/claims/C002.md). Definition 1.1 distinguishes bound renaming from a context's choice of captured names. Parameters are sets of alpha classes.
2. Lemma 3.1 and Example 3.2 spell out binder indices, arbitrary images, lifting, the environment tail and supplying arguments. Lemmas 3.5–3.8 separate exchange, the context test, decomposition and simulation. The transfer only uses invariance of activity along weak head prefixes. The reader's example I I is precisely the counterexample to invariance under arbitrary reduction.
3. The reader suggested replacing passive probes by capture-avoiding substitutions in tests. This would weaken the theorem. Example 3.4 takes M = Ω x I, N = Ω y I and X = {Ω I I}. A free variable changed in an inserted copy must be erased before reaching this closed target, so those proposed tests agree. The permanent final I makes both active profiles false. A binder supplying I to x and a different normal form to y separates them. The original probe quantifier stays.
4. Lemma 4.1 displays the failed-test quantifiers and explains the complexity of all the predicates, including profile equality. Lemma 4.2 provides the closed programs reducing halting. In editing we caught an erroneous draft sentence claiming the second search reached a lambda on nonhalting. Its unbounded stack actually excludes every finite list and it cannot reach a lambda. Compare [the established trace](../paper/spectrum.tex). No proof code changed.
5. The introduction distinguishes Peng's solution of the representation question from this partial obstruction, and the end of Section 5 identifies the open converse. The reader reported no counterexample to the disjoint cover argument.

## Independent formal audit

A separate reader checked the original sheet and Peng's pinned article and sources against the Lean statements without reading this manuscript or earlier reviews. They confirmed that the inputs can be open, contexts can capture, and enumerability of X requires no closure. The omitted degree is independent of X. What is excluded is mutual reducibility, not either one-way comparison separately.

On rechecking [Projects and its consequence](../verification/DivergentProjection.lean#L85), the reviewer corrected their initial summary. K is c.e. in 0″ and U is a **difference** over 0″. If U reduces to 0″ then F itself is c.e. there and supplies the difference. Otherwise U does. The proof makes no strictness claim between the chosen difference and F.

The reviewer asked that the machine model be explicit. Section 6 now gives the two directions of the ordinary tape interpretation on paper. Lean proves the [adaptive machine equivalence](../verification/OracleMachine.lean#L127) with finite prefix tests. It permits unboundedly many stages and adaptive queries. It requires a true answer eventually and forbids an opposite answer at any time. The external infinitary interpretation and the ordinary tape convention remain separate from the Lean statements.

## Publication checks

A clean clone of 6e4e819 rebuilt the eleven pages byte for byte with `python3.12 paper/build_tex.py --cached projection`. All pages were rendered and inspected, the final log had no warnings, and all 30 external link targets returned HTTP 200 or 206. The [paper hashes](../results/papers.json) pin the files.

## Second reading and response

The same manuscript-only reader rechecked 4f2d938. They accepted the capture counterexample and the program transitions. They still considered the paper unsuitable for external review without fuller arguments for finite targets, the divergent-pair simulation, and the nonhalting case of the lower bound. They also asked for sharper source and uniformity statements.

The [next revision](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/167fe0b1164c5ee13d58063b324ec1ab07c62fe1) addresses each point.

- Lemma 1.2 states the exact finite item-4 convention. After a single coinductive unfolding, induction on a finite target combines the finite prefixes for the children. The length of the original reduction need not be finite. The identification of the coinductive relation and preservation under expansion are external results, as recorded in [C002](../research/claims/C002.md).
- Lemmas 3.6–3.8 spell out induction on the generating derivation, the captured hole case and both application positions, lifting under a binder, and induction on a single weak head step. If the left operator is literally a lambda, settlement is impossible by zero steps. This gives the right lambda syntactically before any appeal to agreement on reachability.
- Lemma 4.1 specifies complete traces, the enumeration input and the unrestricted range of substitution images. Lemma 4.2 gives the stack induction. A top reduct of the first program would put a top form on its unique weak head run and prohibit all later root contractions. The reader's stronger proposed assertion that each reduct reaches a particular later state is unnecessary. The second program permanently accumulates more arguments than any fixed list can hold.
- The proof and all 119 inputs to its replay stayed unchanged. A fresh clone of 167fe0b rebuilt the revised 12-page PDF byte for byte. The log was clean. All pages were inspected, including the new breaks. All 30 link targets were retained.
