# Guide to the earlier results

[Current comparison result](../README.md) · [Papers](../paper/README.md) · [Claim index](../research/INDEX.md)

## How hard is comparison?

[Read the paper](../output/pdf/trees.pdf) · [Edit the LaTeX](../paper/trees.tex) · [Lean statements](../verification/Comparison.lean) · [Independent readings](../reviews/trees.md) · [Checked sources](../sources/README.md#comparison-of-trees)

Fix an observation and compare two input terms. The level counts alternating blocks of number quantifiers in a computable test. Completeness also gives a matching lower bound. In the last two rows even comparison with one fixed closed stream is complete. It repeatedly returns the same pair with first field Ω I.

| What we compare | Exact complexity |
| --- | --- |
| Weak-head contextual agreement, an [earlier theorem](https://arxiv.org/pdf/1207.0158#page=32) | Π₂-complete |
| [One primitive recursive choice of X](../research/claims/C024.md), also against Ω I | Π₂-complete |
| [Literal Berarducci trees](../research/claims/C020.md), [pure top contexts or X empty](../research/claims/C021.md) | Π₃-complete |
| [Strong, head or X = {I}](../research/claims/C022.md) | Π₄-complete |

The last result covers every computably enumerable X of normal forms containing I. Every computably enumerable X has the Π₄ upper bound. The levels hold for the corresponding [response tree equalities](../verification/Comparison.lean#L12) by Peng's theorem. Literal Berarducci equality and top agreement can differ on the same pair. [Endrullis, Hendriks and Bakhshi](https://arxiv.org/pdf/1207.0158#page=34) gave the earlier bounds for literal trees. No publication priority is claimed.

[Reading a label](../research/claims/C023.md) is a separate question. Lean proves the two reductions to finding differing labels. The oracle algorithms and the use of Post's theorem are ordinary mathematics. [Which parameters recover β-conversion](../research/claims/C018.md) is also a different decision problem. [C025](../research/claims/C025.md) gives an intermediate many-one degree. [C026](../research/claims/C026.md) verifies that example’s exact Turing degree. [C028](../research/claims/C028.md) realizes two strict intermediate Turing degrees on all pairs. The full range remains open.

## Original question and verification

Take Ω, the term that repeats its own beta step. Both Ω and Ω I fail weak head normalization. Yet Ω I already has top normal form because Ω can never become an abstraction. Now compare Ω I with Ω K, where I returns its argument and K returns the first of two. Four observations agree in every context. Relative activity with X = {I} separates them immediately. The permanent argument matters even though the computation never runs it.

[Five Lean statements](../verification/TLCA18.lean) · [Proof guide](../research/claims/C001.md) · [Infinite targets](../research/claims/C002.md) · [Independent review](../reviews/README.md) · [Replay receipt](../results/README.md) · [Sources](../sources/README.md) · [Status](../STATE.md) · [Index](../research/INDEX.md)

[Peng’s named theorem](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Capture.lean#L197-L199) covers open terms and binding. The [original verification run](../results/replay.json) checked 75 exact axiom sets. Lean and Nanoda accepted the same 3,553 declarations.

## Follow-up · How much can one choice of X detect?

[Four-page paper](../output/pdf/two-tests.pdf) · [Proofs in Lean](../verification/Universal.lean) · [Lower bound](../verification/Finite.lean) · [Independent checks](../reviews/universal.md) · [Rebuild the PDF](../paper/README.md)

Let I = λx.x. The term I I reduces to I. Comparing two equal copies identifies them. Comparing a frozen syntax code with the term separates them. Each comparison uses one fixed, decidable set of closed terms in Peng’s relative activity trees.

| What the set accepts | What equality of its trees means |
| --- | --- |
| [Two identical copies](../research/claims/C004.md) | A common reduct, equivalently beta conversion. This captures agreement for every beta-invariant relative observation. |
| [A syntax code and its original](../research/claims/C003.md) | Reduction in both directions. This captures agreement for every choice of X. |

Even [all sets of normal forms](../research/claims/C005.md) together miss a beta distinction. [Any fixed finite list of extra terms](../research/claims/C006.md) still leaves a counterexample. The two sets above are infinite. Deciding membership does not decide reachability.

The [fixed-test replay](../results/universal.json) checked 125 exact axiom sets and 3,661 declarations. These results build on Peng and [Scott’s pair argument](../sources/README.md#fixed-observations). No priority claim.

## Exactly which sets X recover beta conversion?

[Four-page paper](../output/pdf/classification.pdf) · [Theorem in Lean](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/blob/a49d2297466d8032fc0c7d254fba1136a012717d/verification/TLCA18.lean#L70) · [Definitions and proof](../verification/Classification.lean) · [Review](../reviews/classification.md) · [Verification](../results/classification.json)

For finite pure terms, including open inputs, relative strong activity gives exactly beta conversion if and only if X meets two conditions.

1. **Return.** Every reduct of a member of X can reduce back into X.
2. **Separation.** For each closed pair A, B with no common reduct, choose an order. In some member of X replace disjoint occurrences of reducts of the first term by copies of the second. At least one such choice must leave a term that cannot reach X.

[The proof](../research/claims/C007.md) also shows that exactly the same sets work for observing reachability of X directly. Neither condition refers to contexts. They may require unbounded reasoning.

- [Persistent subterms](../research/claims/C008.md). For every closed A, some x in X retains a reduct of A inside every reduct of x. In particular some member of X has no normal form.
- [Finite queries](../research/claims/C009.md). Even infinite decidable sets of closed terms with return can agree on any prescribed finite list of membership questions and give opposite results.

This follow-up uses Peng's framework. See [related work](../sources/README.md#classification-of-x). The original classification check matched 187 exact axiom reports and replayed 3,778 declarations in two checkers.

## How hard is recovery?

[Four pages and appendix](../output/pdf/indices.pdf) · [End-to-end Lean theorem](../verification/TLCA18.lean#L106) · [Proof guide](../research/claims/C018.md) · [Review](../reviews/indices.md) · [Clean replay](../results/indices.json)

The set of all terms (0 A) A, with 0 a free variable, recovers beta conversion. Its test makes [one literal comparison](../research/claims/C010.md) of two subtrees. A bottom-up finite state recognizer cannot work.

**Recovery is Π₃-complete.** Given a program number, require total bit output and recovery of beta conversion. Lean proves both bounds, including the coding of terms, programs and computable reductions. The [equivalence with partial recursion](../verification/Kleene.lean#L234) covers arbitrary partial programs. The [hardness proof](../verification/Kleene.lean#L296) always produces total programs with primitive recursive membership and return. It leaves only separation to decide.

The same complexity holds for [computably enumerable parameters](../verification/IndexTheorem.lean#L31) and for [primitive recursive syntax](../verification/Certificates.lean#L198). [Return alone](../research/claims/C019.md) is Π₂-complete. These results classify sets of program numbers. They give no time bound.

Under return, [one application](../research/claims/C017.md) suffices to test separation on each closed pair. The tester can be open. See also the [earlier paper](../output/pdf/boundaries.pdf) and [diagonal construction](../research/claims/C011.md#matching-lower-bound).

## When is one replacement enough?

[Three-page paper](../output/pdf/sites.pdf) · [Proof](../research/claims/C012.md) · [Finite thresholds](../verification/Branches.lean#L248) · [Unbounded example](../verification/Hierarchy.lean#L240) · [Review](../reviews/sites.md) · [Replay](../results/sites.json)

One site suffices in terms that can reach X. In actual members, every positive threshold occurs. One decidable X has no uniform finite bound. The [later Lean proof](../verification/UnboundedSearch.lean#L140) supplies the numerical representative used in the paper.

## Which other equalities can X represent?

[Four-page paper](../output/pdf/representation.pdf) · [Criterion](../research/claims/C013.md) · [Obstructions](../verification/Obstructions.lean) · [Program transformations](../verification/Representation.lean#L116) · [Review](../reviews/representation.md) · [Replay](../results/representation.json)

No X gives beta-eta conversion, Böhm-tree equality or Lévy–Longo-tree equality by relative strong activity. The criterion for a beta-extending congruence uses a subset of its classes and a decision procedure on finite reduction graphs.

The [two-page addendum](../output/pdf/effective.pdf) proves the [same equivalence for closed lambda programs](../research/claims/C016.md). [Lean](../verification/Effective.lean#L112) checks the program witnesses in both directions. The [review](../reviews/effective.md) distinguishes this result from the ordinary interpretation of decidability.

## What must every recovering X contain?

[Two-page paper](../output/pdf/unification.pdf) · [Proof](../research/claims/C014.md) · [Shared simulation](../verification/Simulation.lean#L34) · [Size bound](../verification/ConsequencesX.lean#L121) · [Review](../reviews/unify.md) · [Replay](../results/unification.json)

For every n, some member of X has only reducts larger than n, each still containing a redex. One Lean proof now handles the two simulations for the classification and the uniform lower bound.

## One closed term for two proofs

[Four-page paper](../output/pdf/realizer.pdf) · [Direct construction](../research/claims/C015.md) · [The two theorems together](../verification/UnboundedSearch.lean#L144) · [Review](../reviews/realizer.md) · [Replay](../results/realizer.json)

The complexity lower bound and the unbounded replacement example both use one numerical search. Lean now proves that a closed lambda term implements that search, including failure on every input with no successful stage.
