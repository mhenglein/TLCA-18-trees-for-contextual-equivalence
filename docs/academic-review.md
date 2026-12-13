# Degree papers for external mathematical review

13 December 2026. **Ready for expert review.** These are AI-assisted manuscripts with internal AI readings and checked Lean proofs. No external peer review, submission or preprint deposit has taken place.

## Reading order

1. [An intermediate many-one degree for contextual equality](../output/pdf/degrees.pdf) · [LaTeX](../paper/degrees.tex) · [Lean](../verification/TLCA18.lean#L130) · [Review and changes](../reviews/degrees-publication.md). Sections 1–4 prove the separation on all finite open pairs. Section 5 compares prior results. Appendices A–D supply the simulation, finite matrices and both endpoints. Appendix E maps the proof to Lean. The [oracle corollary](../verification/TLCA18.lean#L146) puts this example exactly at 0″.
2. [Intermediate Turing degrees for contextual equality](../output/pdf/turing.pdf) · [LaTeX](../paper/turing.tex) · [Lean](../verification/TLCA18.lean#L161) · [Review and changes](../reviews/turing.md). This separate construction realizes each Σ₃ degree computing 0″. It gives two incomparable strict intermediate Turing degrees. Its hypotheses cover one part of the spectrum.
3. [The Turing degrees of contextual equality for relative strong activity](../output/pdf/hits.pdf) · [LaTeX](../paper/hits.tex) · [Lean](../verification/TLCA18.lean#L461) · [Review](../reviews/hits.md). The classification applies to all degrees. For independent checking of necessity, read [the mixed comparison](../output/pdf/mixed.pdf) and [the two-divergent comparison](../output/pdf/projection.pdf). The construction in the classification article proves the converse.

Credit Xuyang Peng for the five finite representation theorems. The contribution under review concerns the complexity of his fourth equality as X varies. [Sources](../sources/README.md#adaptive-degrees) include the classical priority theorem, an earlier Lean formalization and competing notions of equality. Claims of publication priority would go beyond the evidence.

## Reproduce

Use Git, Python 3.11 or newer, Lean 4.36.0 with Lake, `leanexport`, `leanchecker` and `nanoda_bin` on PATH via the pinned distribution. The Lean script fetches [Peng at 8f335ec](https://github.com/Galuisss/first-visit-trees-lean/tree/8f335ecae545302588613fbad64c0ca75cc20dc6). Use a new output directory outside the checkout. Run the formal check before building PDFs.

```sh
git clone https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence.git
cd TLCA-18-trees-for-contextual-equivalence
python3 scripts/reproduce.py --formal --output ../TLCA-18-review-check
python3 paper/build_tex.py degrees turing hits mixed projection
```

The [full classification receipt](../results/hits.json) covers the later classification and its dependencies. The [source-pinned proof receipt](../results/turing.json) covers [116bc17](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/tree/116bc17949ffc895ae24ddb4af6066558fa00b0b). The proof and runner did not change during paper review. The [paper record](../results/papers.json) covers the actual typeset editions. Use Tectonic 0.17.0 and its Latin Modern fonts. The [standalone sources](https://raw.githubusercontent.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/main/output/TLCA-18-sources.zip) include the build command. References are inline. Each .tex needs only the [local style](../paper/tlca18.sty) and standard TeX packages. See the [build details](../paper/README.md#build) and [receipt interpretation](../results/README.md).

For an independent reading, start with [item 4](https://tlca.di.unito.it/opltlca/problem18.pdf). Check the condition on a redex-sensitive X, an open pair under capture, and the no-path case before opening Lean. The finite statements use ordinary beta reachability. [C002](../research/claims/C002.md) separates the interpretation via strongly convergent reductions. The formal adaptive machine uses coded configurations. The equivalence to finite oracle evidence is checked in Lean. The routine translation of tape machines to configurations is described on paper.

## Venue and author decisions

[Logical Methods in Computer Science](https://lmcs.episciences.org/page/list-of-topics) is a good fit for both computability and lambda calculus. For the original intermediate-degree package I recommend combining the many-one construction and the Turing realization to avoid repeating their common simulation. The later classification warrants separate consideration. An expert should check the necessity argument with its cited companions, the exact overlap and the relative priority before deciding how to group these results. Check [originality and overlapping publication](https://lmcs.episciences.org/page/policies) before preparing a journal version.

* Decide which human contributors can take responsibility for the claims, proof review, authorship order, affiliations and correspondence. Obtain their consent. Keep prior authors' results and this project's contributions distinct.
* Disclose AI involvement in the mathematical construction, Lean development, writing and internal review. Verify current venue and preprint rules before submission. No journal-specific AI rule was established from the pages checked.
* The [author instructions](https://lmcs.episciences.org/page/authors-information) and [submission checklist](https://lmcs.episciences.org/page/authors-submit) call for journal style and a prior public CoRR/arXiv posting including cs.LO. Confirm licensing, source permissions, declared overlaps and any anonymity requirements first. Public Git history and the preprint route can identify contributors. Do not assume an anonymous review process.
* Author decisions and separate authorization are still needed before uploading, submitting or contacting anyone. No byline or institutional identity is assumed in this package.
