# Scope and verification plan

13 December 2026, Codex, base da98e995e333c68cdf31cbad3da52c23db531ef1.

- A001. Check for an existing solution before pursuing finite-state folds. Stop if found.
- A002. Compare Peng Theorem 1.1 with each row of the original. First unpack weak head success using ordinary beta steps. Repeat for top, strong, relative strong and head activity. Check named capture, repeated uses and finite separation. A single hidden closedness or stability assumption would fail the comparison.
- C001. Import the pinned upstream proof. Check both implications on all finite inputs. Test capture, open terms, nonconstant probes, and a redex-sensitive X. Reject any disagreement, unexpected axiom or failed kernel replay.
- C002. Inspect the coinductive extension against the cited strong convergence convention. Separate the Lean bridge from the external theorems. Do not infer a theorem about infinite inputs.
- Compare independent paper reconstruction and source review. Record dissent. Reproduce from clean Git, verify linked sources and remote checks. No new research unless a specific gap survives.

This is a proof audit. No search bound or decision procedure applies.

## Follow-up requested after the audit

[A003](approaches/A003.md) studies fixed target sets and their limits as a separate question. The original verification and problem statement stay unchanged. Test the criteria in C003–C006 by formal proofs, two strictness examples and a uniform lower bound.

## Exact classification requested after the fixed examples

[A004](approaches/A004.md) asks when one parameter gives exactly beta conversion for all finite terms. C007 tests return and disjoint replacements inside X. C008 tests their independence and a structural consequence. Keep the approved five-observation question unchanged.

## Five follow-up investigations

[A005](approaches/A005.md) records the order and acceptance tests for finite-state recognition, exact index complexity, single-site edits, effective representation of other theories and Lean proof simplification. Preserve the classification and separate each boundary result from its open extensions.

The results are [C010](claims/C010.md), [C011](claims/C011.md), [C012](claims/C012.md), [C013](claims/C013.md) and [C014](claims/C014.md). The [replay log](../results/README.md) lists the exact proof boundaries and clean checks. See the individual claims for the program interpretation of the effective results.

Two further Lean checks strengthen this verification. [C015](claims/C015.md) proves that the term used in C011 and C012 exists. [C016](claims/C016.md) supplies closed program witnesses in the two translations of C013.

## Numerical program indices

[A006](approaches/A006.md) closes the gap between the logical reduction and a numerical hierarchy theorem. First reduce separation to [one application](claims/C017.md). Verify PR coding, a finite certificate checker, specialization and single search. Derive [Π₃-completeness](claims/C018.md) and [Π₂-completeness](claims/C019.md) for concrete indices. Prove equivalence to classical partial recursion for both matrices and reductions. Check both outcomes, partiality and capture, then compare independent readings with the [combined proof replay](../results/indices.json).

## Comparing terms for fixed observations

Keep the approved problem unchanged. After [C018](claims/C018.md) the inputs here are term codes with an observation held fixed. Prove the exact complexity of [literal trees](approaches/A007.md), then [top contexts](approaches/A008.md) and [activity](approaches/A009.md). Reuse one closed reference, allowing arbitrary open inputs in the upper bounds. Separate the [reader lower bounds](approaches/A010.md) from the ordinary oracle algorithms. Test [parameter dependence](approaches/A011.md) with an explicit Π₂-complete example. Review the reduction and upper-bound quantifiers, then reproduce from clean sources.

## Publication requirement for every paper update

[Issue 41](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/41) covered the first ten project papers. [Issue 46](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/46) covers all eleven, including C025. Maintain real editable LaTeX and the matching compiled PDF on public main, with direct README links, the local style, source citations and a reproducible build. Work sequentially on this shared machine. Check a clean build, inspect rendered pages, and verify the pushed source, PDF and links before reporting publication. Keep this requirement for later updates. Only publish this project's own work.

## Intermediate many-one degrees

[A012](approaches/A012.md) follows C024. Prove an all-pairs upper bound for both polarities via finite replacement paths, test both constant comparisons and diagonalize. Require clean kernel replay, independent readings, and editable [LaTeX sources](../paper/README.md) with matching PDFs on public main for each new or revised paper.

## Turing degree question

Follow [A013](approaches/A013.md) on [Q001](questions/Q001.md). Check both strict oracle inequalities and publish the reviewed proof with editable LaTeX, the matching PDF and clean verification on main.

[Issues 56](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/56) and [57](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/57) extend the publication requirement to the twelfth paper and the academic revision of C025. Keep editable LaTeX, matching PDFs, the scoreboard URL, source notes, independent internal readings and pinned replay evidence on public main. Preserve this for subsequent revisions. The [submission decisions](../docs/academic-review.md) remain with the project owner.

[C026](claims/C026.md), [C027](claims/C027.md) and [C028](claims/C028.md) resolve Q001 in the positive. The strict many-one example has Turing degree 0″. Two different primitive recursive parameters realize incomparable strict intermediate Turing degrees. The full spectrum and [Q002](questions/Q002.md) remain separate.

## Full Turing spectrum

[A014](approaches/A014.md) covers the classification requested after Q001. Prove the uniform necessary bounds, test realization in and across the remaining intervals and keep [Q003](questions/Q003.md) open until the independent characterization has been proved in both directions. Publish each reviewed milestone as editable LaTeX with matching PDF and clean proof evidence.

[A015](approaches/A015.md) tests the first interval with frozen targets. [Issue 67](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/67) covers separate review and verification for C029 and C030. [Issue 66](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/66) records the permanent journal style and standalone LaTeX package for all papers. Complete the ongoing investigation before changing earlier manuscripts. Use journal style for new articles.

[A016](approaches/A016.md) tests a necessary difference-of-enumerations condition on pairs without weak head forms. Keep the realization question open. See [issue 68](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/68) for formalization and [issue 69](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/69) for the independent computability question.

[A017](approaches/A017.md) tests whether the necessary condition of A016 excludes an intermediate degree. Publish the two implications together if verified.

[C031](claims/C031.md) and [C032](claims/C032.md) establish the projection condition and an omitted degree. Next test [unique witnesses](../notes/2026-12-13-projections.md) under the explicit assumption that the degree computes 0″. Keep the other cases open. The proof checkpoint also starts [issue 66](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/66) on the completed papers. Preserve every existing public PDF path, source, authorship and active worktree.

## Publication and future revisions

[A018](approaches/A018.md) covers the fourteen articles at the completed proof checkpoint. Follow the [permanent publication rules](../AGENTS.md#publication-standard-for-every-manuscript-and-revision). Keep the editable sources, standalone archive, PDF paths, links to declarations and reproducible checks together. Refresh the archive for any change in the sources. Keep the spectrum question separate.

## Numerical condition in the upper interval

[A019](approaches/A019.md) tests whether a disagreement problem computing 0″ meets the projection condition exactly when it can be built by two successive relative enumerations from 0″. Test an equivalent single-witness form, including tail queries. Keep the realization problem and the cases without access to 0″ open.

[C033](claims/C033.md) verifies these two descriptions. For a realization, a useful target is a pair of streams with at most one differing row. Require a decision procedure in the proposed degree for arbitrary pairs and contexts. No conclusion about unrestricted sufficiency follows from the numerical equivalences.

[A020](approaches/A020.md) tests the relative 2-REA converse. The components are primitive recursive tapes, frame preservation, finite path refinement, and comparison under an adaptive oracle for the proposed degree. Preserve the question off the cone.

[C034](claims/C034.md) establishes necessity and realization on this cone. Preserve this scope when citing the result. Next test [comparison with a permanent marker](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/81) for a difference over the second jump computing the first jump. Seek positive finite certificates of disagreement once finitely many difference bits are fixed. Separately test whether a [single-witness presentation](../notes/2026-12-13-stage-cost.md) is available at every degree meeting C031.

[A021](approaches/A021.md) now tests positive endpoint witnesses for disagreement. Check the formal interval theorem, both adaptive reductions, the subdegree consequence, the separate manuscript reading and formal audit. Do not assume every incomparable degree has a representative of the required form.

## Remaining incomparable degrees

[C035](claims/C035.md) completes [A021](approaches/A021.md) for all differences and the lower cone. The [inventory](../reviews/local-inventory.md) resolves the relation of three historical Lean modules and nine journal variants to the released results. The private clock repair is separate from the verified dependency graph.

For [Q003](questions/Q003.md), first test [issue 85](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/85) in a separate worktree. Compare a term without a weak head result with one reaching either a variable spine or an abstraction. Seek an exact projection without an extra enumerable set. Separately test whether the witness bound needed by the tape proof is forced in the remaining degrees. Keep full classification open until necessity and realization agree.

[A022](approaches/A022.md) tests whether one can drop the extra enumerable disjunct. Verify the passive case where an exposed abstraction can agree with a divergent term, the neutral case by non-enumerability, and the precise two reductions used to bound the projected witness relation. Check that the proof inspects only ordinary finite contexts and substitutions.

[C036](claims/C036.md) proves the pure projection in [A022](approaches/A022.md). Next separate the selection problem from the cost of deciding arbitrary comparisons. Test whether the method of C035 can control replacements of whole sequences as in C034. Require an oracle procedure valid when F does not compute 0″. A result for finite rows alone would leave the necessity of the bound open.

[A023](approaches/A023.md) tests a different route. Spread each witness over every infinite enumerable test by a coloring computable in 0′. Prove that every distinguishing test on a finite path is the intersection of a row with such a test. Include finite and empty tests in the oracle algorithm. This could eliminate the need to bound witness positions.

## Complete classification

[C037](claims/C037.md) completes [A023](approaches/A023.md) and [A014](approaches/A014.md). The full numerical condition is necessary and sufficient. The [two adaptive reductions](../verification/TLCA18.lean#L446) use the same primitive recursive parameter. [Q003](questions/Q003.md) is answered. Keep the possible strengthening to bounded or unique witnesses separate. It is unnecessary for this proof. Maintain editable LaTeX, matching archived sources and PDFs with every paper update under the [publication standard](../AGENTS.md#publication-standard-for-every-manuscript-and-revision).

## Numerical witnesses on 14 December 2026

[A024](approaches/A024.md) and [C038](claims/C038.md) show that requiring even finite rows would omit an attainable degree incomparable with 0″. The unrestricted classification stands. [Q004](questions/Q004.md) asks whether the existence of a finite-row presentation implies the existence of a unique-witness presentation at exactly the same degree. First test two witnesses per row, allowing new representatives.
