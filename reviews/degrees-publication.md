# Many-one manuscript review

13 December 2026 · [Issue 57](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/57) · [Issue 60](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/60) · [C025](../research/claims/C025.md) · [Reading copy](../output/pdf/degrees.pdf)

These are internal AI readings. External peer review has not taken place. The [first edition](degrees.md) had its own reviews.

## Original and manuscript only

A fresh reader read item 4 of the [original problem](https://tlca.di.unito.it/opltlca/problem18.pdf) and the manuscript at 03993a4 before seeing any proof files or earlier reviews. They reconstructed the pulse coding of a Π₂-complete set, the clocked membership test, simulation of a replacement and the two comparisons with Ω and Ω I. Their reconstruction distinguished the path threshold, independent of context, from the stage that can depend on the context. They recovered both endpoint strategies. They found no counterexample but withheld a full pass pending clarification.

| Concern | Revision at 5a2c4df |
| --- | --- |
| The lower strict inequality skips complementation | Page 4 reduces E_Y to S, then complements both sides of the proposed reduction using the same map before diagonalizing. |
| Factorization needs to rule out *any* finite top reduct | Page 5 states and proves the top-prefix lemma using Peng's Red.factor and confluence. |
| The finite matrices need explicit bounds | Page 6 defines the bounded root bit, both exposures, parity, invalid codes and the separate path witness. |
| The lower endpoint relies on an informal intersection | Page 7 defines the allowed indices and links, proves decrease, transitivity and the two implications, then uses token rigidity. |
| The stream rule appears circular | Page 8 uses finite derivations. Every tail pair is an axiom under the all-rows assumption. At a step only one axiom at the successor index is needed. No coinductive appeal is necessary. |
| Strong convergence uses external identifications | Page 5 names the precise Czajka results and keeps the finite theorem separate. |

The same reader rechecked the changes at 5a2c4df and cleared the substantive objections. They requested an explicit reminder of contextual closure. The [manuscript at ae297c7](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/blob/ae297c706197991b00b30d2440535b07e88f2fa4/paper/degrees.tex) adds closure under related substitutions and capturing contexts. Transitivity of the auxiliary stream relation is unnecessary. Four proof links were retargeted to the relevant definitions. [Revision 77624b7](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/77624b7a5f8528e7a60245ca6cd7c63b5395afd6) also makes the shared clock reduction explicit following the [companion review](turing.md).

## Separate formal reading

The [formal reader](turing.md) checked the earlier chain, all finite open inputs, the two higher-level matrices, and the new [manyOneContrast](../verification/TLCA18.lean#L146) against the original setting, independently of the paper reader. The oracle interpretation at 0″ now has a Lean proof. The claim of strict *Turing* inequalities uses a different X and a [different theorem](../verification/TLCA18.lean#L172). No unresolved mathematical objection was reported. See the [combined replay](../results/turing.json).
