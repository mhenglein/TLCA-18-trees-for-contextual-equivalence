# Independent review · 13 December 2026

Two read-only AI reviewers examined Peng’s [paper](https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf) and [proof](https://github.com/Galuisss/first-visit-trees-lean/tree/8f335ecae545302588613fbad64c0ca75cc20dc6) through different routes. The integrator checked the objections against those exact sources and [local declarations](../verification/TLCA18.lean) at 12b50d3. Neither reviewer authored the proof or the local checks.

## Fresh reader, original and paper only

The reader reconstructed the argument without opening Lean. The finite list of arguments that remain in place determines relative activity by reachability of X (pp. 2–4). A context can be fed to the term one constructor at a time, even with capture and multiple uses (pp. 5–6). Two probes find a demanded slot. When none is found, only relative activity can still need a decision on the retained arguments (pp. 7–9). The reader accepted this as a substantive model, but requested formal checks of capture, synchronization and the extensional residual rule before accepting the claim.

The reader challenged the implication from relative success of U I to success of U, giving U = λx.Ω. **Resolved.** Page 10, proof of Theorem 5.1, explicitly assumes U has a floor. The counterexample is an abstraction and has none. [Floor.drop](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/ThreeTests.lean#L11-L13) requires this witness. It is used by contradiction in three_tests to exclude a floor, not to infer success for all U. This additional arity result is independent of Theorem 1.1.

The reader’s shorthand about finite X means a set of finite terms. Its cardinality is unrestricted. Example 4.4 distinguishes the Berarducci trees of Ω I and Ω K. Both Lévy–Longo trees here are bottom, so this example alone says nothing about strictness for Lévy–Longo trees.

## Source and proof reader

A separate reader compared Observation, Beta, Programs, Capture, Recovery, Scout, Examples and Infinitary with the original and Kennaway et al. Definitions 33, 36, 39 and 46. The reader found no finite quantifier mismatch. They confirmed open named capture and the equivalence with ordinary beta steps. They flagged the external interpretation of infinite targets, including the use of de Bruijn trees rather than a formal conversion theorem for named infinite syntax.

**Dissent on independence.** This reader judged that the generic predicate-based dialogue construction alone would be inadequate and requested justification for accepting response. The [integrator's answer](scope.md#is-the-tree-just-a-list-of-tests) traces the operational definition, gives an early leaf covering infinitely many fillings, and isolates the residual quantifier. We accept the model on the stated criterion. We do not claim a completion-free construction for arbitrary X.

## Disposition

The [proof guide](../research/claims/C001.md) checks both directions, including the decreasing measure for finite programs. The [integrator readback](scope.md) and [kernel replay](../results/README.md) address the formal checks. [C002](../research/claims/C002.md) records the mathematical bridge outside Lean. Neither review establishes publication priority or official acceptance.
