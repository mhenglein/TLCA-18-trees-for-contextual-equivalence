# Review of the classification of X

13 December 2026. [Proof revision a49d229](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/a49d2297466d8032fc0c7d254fba1136a012717d), issues 11–14. These independent AI-assisted readings complement the proof replay. They do not establish publication priority.

## Definition and source review

A separate reviewer read the original problem, the three new modules, the ordinary-step theorem and the pinned upstream definitions. The reader found no counterexample, circular dependency or hidden qualification on X. The integrator checked the exported statements and proof dependencies.

- [TLCA18.recovery](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/blob/a49d2297466d8032fc0c7d254fba1136a012717d/verification/TLCA18.lean#L70) ranges over all finite M,N. On the left it compares agreement for all named contexts using ordinary beta steps to the existence of a common reduct, also by ordinary steps. Peng's reduction theorem equates finite chains of parallel and ordinary beta steps. The local conclusion has exactly Returns X and Separates X.
- [Edit](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/blob/a49d2297466d8032fc0c7d254fba1136a012717d/verification/Classification.lean#L17) recurses through syntax or replaces an entire subtree. Each chosen occurrence may be a different reduct. The right term at each cut is exactly B. Only the tested pair must be closed. The proof of sufficiency uses one common prefix and Peng's named_order only after proving stability of direct success. Repeated uses are justified by the forward direction of many_iff, specifically Below.many.
- [Trace](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/blob/a49d2297466d8032fc0c7d254fba1136a012717d/verification/Classification.lean#L127) tracks closed payloads reducing independently. A mark is an application with Ω on the left. It cannot overlap a root redex. Substitution covers duplication and erasure. Root activity uses simulation in both directions. The last application of a successful form may itself be a mark. The proof handles this by editing the payload alone. It separately treats the empty argument list.
- [Persistence](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/blob/a49d2297466d8032fc0c7d254fba1136a012717d/verification/ConsequencesX.lean#L99) fixes x after the closed input but before its reductions. The internal occurrence and reduct may change. [Labels](../verification/Labels.lean#L103) tests a family with no enabled label and with one or more. The witness of failure in finiteQueries is independent of the query list.

The reviewer emphasized three limits. Separation still uses reachability and unbounded quantifiers. The negative result concerns access to membership answers. The general label test is relative to its Boolean function. The specific all-off and single-on functions are computable. These limits are explicit in [C007](../research/claims/C007.md) and [C009](../research/claims/C009.md).

## Reproduction

The [fresh-source receipt](../results/classification.json) includes the exact revision and proof input hashes. All 187 axiom reports matched. Lean and Nanoda both checked 3,778 declarations. There are no formal placeholders or bounded search assumptions. This establishes the Lean statements with the pinned dependencies. The interpretation of infinitary reductions in [C002](../research/claims/C002.md) is separate.

## Independent paper reading

A fresh reader reconstructed both directions and the consequences from the problem conventions and the paper without opening Lean. The reader accepted the finite classification subject to exposition concerns. The note concerns X in Peng's relative observation. It makes no separate construction of all five trees. The [target convention](../research/claims/C007.md#instantiation-for-the-separate-target-convention) is discussed separately.

- The reader requested precise quantifiers for failure of separation. Pages 1 and 3 now specify the order, member, disjoint positions and reduct choices. Failure for a pair has to hold in both orders.
- The reader proposed changing B to Ω B in the whole-mark case. That would edit a different term. The application case of [Trace.active](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/blob/a49d2297466d8032fc0c7d254fba1136a012717d/verification/Classification.lean#L250) supplies X a when the traced active form is Ω a. It supplies no premise X (Ω a). The edit starts at the member a, replacing its root by B. Return transfers reachability from B to b. The channel then gives relative success on Ω b. Page 3 now identifies the starting member and the application premise explicitly.
- The reader asked for more detail on capture, substitution, root activity, the zero-argument case and the saturation argument. Pages 2–3 give the congruence and induction steps. Page 4 specifies literal occurrence in every reduct. The text proves the direction of saturation used for sufficiency. The reverse implication uses the channel.

The integrator checked the revisions against the declarations and inspected all four rendered pages and the proof links. These were prose revisions only.
