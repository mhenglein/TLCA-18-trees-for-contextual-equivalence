# Review of the shared simulation

13 December 2026. Issues 19 and 20, [proof revision b4b089d](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/b4b089da0b9cafaf4c3ced50224fda428f28d083), previous proof inputs [d49080c](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/d49080c4101b425effb49ce4c240fb89027802d7).

## Reconstruction

A fresh reader reconstructed the two-page follow-up from the original problem and the earlier classification. They confirmed the count n+22, the uniformity over all reducts of one member, both edit orientations and the simultaneous pair for all bounded sets. Their suggestions made the parallel-step condition, the two payload sets, the size argument, the endpoints of the matched reductions and inclusion of zero-step reducts explicit in the [paper](../output/pdf/unification.pdf). We checked the rendering and the 25 links, including the theorem names at the specified source lines.

## Formal review

A separate reviewer compared the changed sources to the original problem and pinned Peng definitions. They checked the two sets of marks, asymmetric reversal, pointwise substitution beneath binders, renaming, context filling, simulation of root contraction, and both directions needed for root activity. No lost hypothesis or quantifier change was found. The surrounding syntax may be open. The marked payloads must be closed. Only finite reduction is used.

The reviewer noted that the literal Lean conclusion is absence of Normal. On finite terms this means there is a redex by structural induction. A redex-free application has redex-free children and its left child cannot be a lambda. It must have a variable head, giving the application rule of [Normal](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Normal.lean#L6). Conversely, no rule of Normal builds a redex. Here the proof also exhibits a subterm containing Ω.

## Compatibility and evidence

From the old axiom manifest take the 319 names beginning with TLCA18. In order, issue one #check for each after importing TLCA18, setting format.width to 100000 and pp.fullNames, pp.explicit and pp.universes to true. These were run in two module paths for the old and new revisions with Lean 4.36.0. The 87,200 output bytes match exactly, SHA-256 `4749edb8ebee3a392006ee5f309ce02de6941a948540dc6fa678bf104b1ff7e2`. All 384 earlier axiom sets match. The [combined receipt](../results/unification.json) adds 17 audits and both kernels accepted the same 4,711 declarations.

Printed type equality alone would not show that two definitions still express the same relation. [C014](../research/claims/C014.md) compares all the rules. The old Mark and Trace inductives are specializations of one inductive now. Their constructor eliminators changed. Explicit Mark.swap and Trace.mark applications are available as theorems. Old proof scripts matching directly on swap need to use mark followed by the two Large.index witnesses. The change shares eight proof bodies while keeping the theorem interfaces. It does not reduce the total line count.
