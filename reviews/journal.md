# Review of the journal edition

13 December 2026 · [Integration and public checks](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/66) · [Paper index](../paper/README.md) · [Hashed inputs and outputs](../results/papers.json)

## Scope and method

Compare the twelve earlier papers with [1edf5ad](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/tree/1edf5ad18ab4b1d1e0a1c27e06486db28bee8d4b/paper). Their previous editions are the same at the [release base](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/tree/6fe08140576c045d51fd2e63017d821ee700740b/paper). Keep the two journal articles, spectrum and projection, byte for byte. The editor and two contributing writers worked in separate checkouts. The editor took over the source drafts for [four articles](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/72) and [five articles](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/73) before making final changes. All original paths remain. The contributing checkouts retain their drafts.

The editor checked the hypotheses, examples, scope statements, named declarations, references and links. Three further internal AI readers read the new articles before comparing the earlier sources and relevant formal statements. Their reports are independent of the drafting work. These are internal checks. External peer review and decisions about authorship, disclosure and submission remain separate. The publication adds no theorem or authorship claim. Xuyang Peng receives credit for the five original finite representation results.

## Comparison and degree papers

- [Trees](../paper/trees.tex). The reader confirmed the bounds, including literal Berarducci equality and comparison against one fixed term. The theorem now identifies the transfer to Peng's observations separately. Section 4 distinguishes the stream simulation from the use of Peng's theorem. Appendix B distinguishes the Lean reductions from the mathematical algorithms for reading labels.
- [Many-one degrees](../paper/degrees.tex). The reader found an implicit path-validity condition in Section 4. Both displayed matrices now agree with Appendix B. With no path, agreement fails and disagreement holds. The strictness proof identifies the comparison whose composite reduces the complement. The scope remains all finite open pairs. The adaptive degree of this example is exactly the second jump.
- [Turing degrees](../paper/turing.tex). The reader accepted the construction and priority proof but questioned whether the cited exclusion paper was available at the comparison base. That concern applied to 1edf5ad. The [cited revision](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/6e4e819a49e8cc0e94c54c197ed30ad6ddc76a82) is an ancestor of 6fe0814 and the [complete companion](../output/pdf/projection.pdf) and [source](../paper/projection.tex) were already on main before this edition. The revised statement specifies the two joins with the base oracle. Section 1 names the interval containing an omitted degree without asserting a full classification.

## Fixed tests and representation

- [Two tests](../paper/two-tests.tex). The reader checked the direction of the frozen test and the size obstruction. We separated the finite-list corollary and gave the all-normal example. The [obstruction proof](../verification/Finite.lean#L142) uses Peng's four other observations in Lean. The source now makes this explicit.
- [Recovery](../paper/classification.tex). The matching, capture and tree arguments survived comparison. We made the equivalence of direct and relative recovery explicit. The finite-query discussion treats both polarities.
- [Representation](../paper/representation.tex). The example of a specified union of classes concerns the basis problem for that particular set. It does not exclude other class choices for the same congruence. We restored the positive equal-pair construction and citation.
- [Replacement sites](../paper/sites.tex). The reader caught an ambiguity. In the first assertion the source may reach a member. In the strict threshold and unbounded examples the source itself has to belong. The definition and example now distinguish these requirements. We linked both the conditional construction and the later proof of the closed search hypothesis.

## Diagonal construction and effective programs

The editor checked the earlier conditional results against the later discharges. The finite test in the diagonal proof constructs syntax without running the unbounded search. The article on program indices now gives the exact return and separation tests, both quantifier orders, the diagonal argument hiding an inequation, and the two different specializations.

The third reader found no theorem mismatch. We acted on these qualifications.

- [Boundaries](../paper/boundaries.tex). The original external lambda-definability step is explicit. The protection lemma now cites the closed realizer and explains why its infinite deterministic run rules out reduction to Church zero.
- [Program indices](../paper/indices.tex). Direct primitive recursive scheme evaluation and the single-search enumeration have separate acceptance conventions. We checked the suggested attribution change against [Peng's named_order](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Capture.lean#L179) and [the local padding proof](../verification/ApplicationTest.lean#L79). Both contributions are now distinguished.
- [Effective programs](../paper/effective.tex). The profile and its two inference rules are displayed. Maximality now quantifies over every containing congruence preserving that profile.
- [Realizer](../paper/realizer.tex) and [unification](../paper/unification.tex). The reader reported agreement with the pinned search, syntax, persistence and size proofs. No new hypothesis was added.

## Unchanged papers and dependencies

[The spectrum article](../paper/spectrum.tex) keeps its [original internal review](spectrum.md) and historical page pointers to a fixed revision. [The exclusion article](../paper/projection.tex) retains the [formal and mathematical reviews](projection.md). The final manuscript-only reading raised two points. The reader withdrew both after checking the following distinctions.

1. The proof of decomposition uses induction on the environment premise only in the variable case. In the application cases the desired conclusion asks for related child pairs. The generating rules construct those proofs directly. No induction hypothesis on a newly constructed child is needed. Compare [Related.view](../verification/DivergentClosure.lean#L75).
2. In Lemma 1.2 a coinductive reduction to a variable gives a finite reduction to that variable. For an application or abstraction it gives a finite reduction to the same outer constructor and coinductive reductions on the children. It need not be an initial segment of a particular transfinite sequence. [Czajka](https://lmcs.episciences.org/6194/pdf), Definition 4.2 and Corollary 6.6, provide the change of description. Lemma 5.45 and Theorem 5.46 supply preservation of root activity under expansion to the finite predecessor. These external dependencies remain separate from the finite Lean result. The reader suggested emphasizing the dependence and the direct use of the rules. See also [C002](../research/claims/C002.md).

## Publication checks

From a new Git clone of [578ec2b](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/578ec2b6fbe0ce62a2e3a765b3a1365c667adfe3) we reproduced the standalone archive byte for byte. We unpacked it to a separate empty directory with no checkout, then built every paper sequentially with Python 3.12.5 and Tectonic 0.17.0 using cached TeX resources. All fourteen PDFs, all fourteen LaTeX files, the style and builder matched Git byte for byte.

The 94 A4 pages were rendered and inspected, with changed pages rechecked after corrections. The final logs passed the checks for missing glyphs, overfull boxes and unresolved citations or references. All 251 internal jumps resolved. The 525 external annotations contain 434 distinct targets. Each article retains every one of its earlier destinations, including all 422 distinct targets across the prior editions. Requests to all 207 distinct addresses without fragments returned HTTP 200 or 206. We checked 366 GitHub line or heading fragments against 150 source files, including the pinned proof revisions. A temporary timeout on the thesis link resolved on retry. These checks cover link reachability at review time.

All 119 source hashes in the [formal receipt](../results/projection.json) still match. The article conversion preserves the source links and proof qualifications. Previously pinned editions remain available in Git. Current guide and claim references use section or appendix numbers. The original reviews continue to refer to the versions they examined. Check the [receipt](../results/papers.json) against the publication revision and the [integration issue](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/66) for the exact main commit and remote readback.
