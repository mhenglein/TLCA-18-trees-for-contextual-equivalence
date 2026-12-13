# Two fixed parameters and the lower bound

13 December 2026. Review of [bc932f4](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/bc932f48d7693d0c7b7b0671b979db3d8ff79df7) for issues 6–10. These are AI-assisted checks. They do not establish priority or replace independent human review.

## Independent source reading

A separate read-only reviewer inspected the two new Lean modules, including open inputs, named contexts, the order direction, reachability, and the obstruction. The reviewer reported no outstanding proof gap. This was a source reading. The integrator separately ran the [clean replay](../results/universal.json).

- [C003](../research/claims/C003.md). The closing prefix covers the maximum of both widths. The translation via named_order needs weak head stability. Assuming full beta stability here would lose the directed result. The frozen code preserves raw indices. It is injective even under binders, since a frozen child cannot start with an application. The conclusion of exactOrder is Red N M. The redex I I checks the direction.
- [C004](../research/claims/C004.md). Reducing one component destroys literal twin membership. Confluence is used twice to restore reachability. Stable asks for invariance of success. An independent literature reader recovered the equal-copy comparison and identified the [Scott antecedent](../sources/README.md#fixed-observations). The proof closes the two components before pairing them.
- [C005](../research/claims/C005.md). A visit exposes the permanent argument. For a context with no visit the proof uses passive_forces. Both cases matter because a retained argument can hide a copy. The reviewer flagged the singleton {Ω} as a counterexample to extending this particular pair beyond normal sets.
- [C006](../research/claims/C006.md). The repaired witnesses depend on the bound. Mark.step transfers contractions including copying and erasure. Mark.root transfers the universal quantifier over reducts by symmetry. Mark.active needs both the size of a mark and the size of its argument. In exceptions the list precedes the existential pair and the parameter follows it. The singleton containing the chosen payload still separates if chosen afterwards.

## Evidence and limits

The [proof inputs](../verification/) match the hashes in the receipt. The 125 axiom sets and dual replay cover the formal statements. The proof is for finite terms. The implications about finite families use a union of finite lists. There is no claim that membership gives a procedure for deciding contextual equivalence. No changes to Peng’s sources were required.

## Paper-only objections and revision

Two readers reconstructed the argument without the new Lean sources. One accepted the main route subject to scope. One found the three-page version too compressed to check independently. The four-page revision addresses their objections.

- This is a result about two choices of X in Peng’s existing trees. The lower bound limits parameters of bounded nonnormal size. It does not limit branching or arbitrary tree models. Agreement on the other four modes uses Peng’s Example 4.4 explicitly.
- Closing x and y separately can identify them. Page 4 closes the union of the names in a fixed order and explains why opening projects every step.
- Relative success can be lost by reducing the argument of Ω. Page 4 proves the channel lemma, extends the twin argument to the entire successful spine including zero arguments, and gives the I I example for E.
- The implication for all X needs both directed reductions. Pages 2 and 4 give the two transfers and then specialize to E for the converse.
- Page 3 now details the context induction, lifting under binders, simulation in both directions, the zero-argument root case and reattaching an identical argument.

The integrator checked the revised arguments against the same declarations. This revision changes exposition only.

On rereading the fourth page the initially skeptical reader withdrew the quantifier objection and asked for more explicit structural lemmas. The final text gives the three equations for freeze on page 2, inverts the four rules of Mark on page 3, and proves spine preservation by induction on steps on page 4. See [freeze](../verification/Universal.lean#L84), [Mark.active](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/blob/bc932f48d7693d0c7b7b0671b979db3d8ff79df7/verification/Finite.lean#L160) and Peng’s [Active.preserve](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Observation.lean#L132). These last clarifications were checked by the integrator.
