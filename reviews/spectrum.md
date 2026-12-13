# Independent readings of the spectrum bounds and the first interval

13 December 2026 · [Issue 67](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/67) · [Proof b93c1be](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/b93c1be31bacfb1431916c5c6ef7b7f5688da816) · [Paper 66518fd](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/66518fdc3e959c4886f5a906cfdbf42698409964)

These are internal AI reviews. No external peer review has taken place.

## Paper reconstruction before Lean

The first reader used only the [original sheet](https://tlca.di.unito.it/opltlca/problem18.pdf) and [article](../paper/spectrum.tex). The reader initially rejected the universal lower bound, interpreting the second infinite run as also contracting the root infinitely often. That would make both terms successful at stack length zero. The reader separately found the fixed-target route coherent, subject to the matching and enumeration arguments.

**Recheck and response.** The program code did not change. The revised proof gives the actual states in order. The reader retraced the second program, distinguished the redex in its left spine from a redex at the root of the entire application and withdrew the objection. Each bare Vₙ reduces to Vₙ₊₁ I. Since Vₙ₊₁ runs forever, factorization excludes any abstraction reduct. Thus Vₙ has a reduct from which no root redex can be reached. The later states rule out every positive finite spine length. The first program's third contraction supplies the counter at the root. We added both statements explicitly after the second reading.

The reader also requested the finite item-4 interpretation, the complement step for the two joins, the external dependency of the upper endpoint and the shape of the numeral at a swapped token. The revised paper explains each, with a reference to Definition 5(8) of Severi and de Vries and Peng's finite-parameter bridge. The reader accepted these corrections. The separate claim about compactness of two-sided witnesses remains open.

## Formal audit

A separate reader checked the Lean sources at 66518fd against the original, including [the public statements](../verification/TLCA18.lean#L194), both searches, support, the frame parser and the reduction to one halting question in each direction. This was a static review with no builds. The reader found no blocking mismatch. The proof files matched the clean proof revision.

* The lower reduction outputs closed pairs, including success at stage zero. It is independent of X. The input problem permits open terms and named capture. Mutual reduction suffices without assuming stability of X.
* For enumerable X the third-jump enumeration is for disagreement. The bound on equality uses a fourth jump. A total computable characteristic function suffices, even if its running time has no specified bound.
* A fixed unreduced target bounds the relevant group indices. One point of precision in the review is that its node count bounds the indices only. The level where they stabilize can be arbitrarily late. No effective bound on that level is used.
* [Paired.realize](../verification/PairedDegree.lean#L94) has a many-one lower direction for a Π₂ representative. [belowSecond](../verification/PairedDegree.lean#L101) moves to complements and adaptive reductions. The strict incomparability is stated for Turing reductions. The raw frame membership test has no beta-invariance requirement.
* The reviewer traced the dependencies on the prefix and adaptive machine results, the singleton identity theorem and relativized Friedberg–Muchnik. The axiom inventory contains only propositional extensionality, classical choice and quotient soundness. The separate clean replay supplies the execution evidence.

## Reproduction and scope

The [replay](../results/spectrum.json) covers all 108 proof and checker inputs at b93c1be. All 29 repository tests passed. The exact 1,294 axiom sets passed, followed by Lean and Nanoda replay on 6,774 declarations. A fresh clone at 66518fd reproduced the seven-page PDF byte for byte. All seven pages were rendered and inspected. We checked the 23 distinct external destinations in 26 PDF link annotations, including the exact declarations. A publisher redirect for Friedberg initially returned HTTP 403. The final paper links to the publicly accessible primary copy at PubMed Central.

The new results establish universal bounds, endpoint attainment and a first-jump realization theorem. They leave the full characterization [Q003](../research/questions/Q003.md) open.
