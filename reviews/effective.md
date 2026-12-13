# Review of the closed program criterion

13 December 2026. Issues 20 and 22, [proof inputs fa6b41b](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/fa6b41ba4ad9a6d72ffa47867d64d36eac84fde8). [C016](../research/claims/C016.md) concerns the fourth observation on finite pure terms. [C013](../research/claims/C013.md) gives the general algebraic and effective criterion.

## Paper reconstruction

A fresh reader started with the original question, then read the [addendum](../output/pdf/effective.pdf), the [earlier criterion](../output/pdf/representation.pdf) and the [search construction](../output/pdf/realizer.pdf). They reconstructed both directions and found no substantive gap. In particular, stage enumeration alone gives only a positive test. In the reverse direction an enumerated term either has a path crossing the required rank or has a finite closed set of reducts. In the latter case one chooses a reduct of maximum rank. This gives a reachable accepted term in both cases.

The reader stressed the graph promise, the universal quantifier over representations, and the distinction between relative activity and the other four observations. The result concerns existence of closed programs in this model. The ordinary computability assertion in C013 uses the separate algorithmic argument there.

## Source and declaration review

A separate source reviewer compared [Effective](../verification/Effective.lean), [Basis](../verification/Basis.lean), [Representation](../verification/Representation.lean) and the claim. They found both directions sound.

- Given a closed program for the membership test x, apply [enumerate](../verification/Effective.lean#L82) and [finiteGraph](../verification/Effective.lean#L87) to its witness. These realize the two fields of present x. The algebraic facts and specifications are exactly those in [extract](../verification/Representation.lean#L116).
- Given the two closed programs, apply [build](../verification/Effective.lean#L102) to their witnesses in turn. This realizes the earlier function accept. [realize](../verification/Representation.lean#L121) uses the hypothesis that E contains beta conversion.

Each application uses [Real.ap](../verification/Realizer.lean#L24), including the closedness proof. Programs inspect open syntax as data. No hypothesis identifies all Boolean functions with programs. The finite graph procedure must give a bit on every valid representation of its arguments. Correctness as a membership test is required only on a closed graph containing the query. The representation relation imposes no behavior on malformed codes.

## Reproduction

At source review time the combined result was pending. The later [clean replay](../results/effective.json) reports 29 repository tests passed and both Lean and Nanoda accepting 4,918 declarations. All 510 exact axiom sets matched. Each earlier set from cd4c546, a008f0a, be85f9a, 94827a4, 521f3f6 and ccc3fa4 is unchanged. We inspected both rendered pages and checked the 19 links, including the linked declarations. The positive control realizes the single syntax comparison. The negative control rules out the data for an equivalence identifying Ω with its eta expansion. This result is internal to the specified model. It needs no theorem identifying all programming models.
