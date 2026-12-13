# TLCA 18 · Trees for contextual equivalence

**Can a tree capture each of the five ways to compare pure lambda terms in every context?** Yes. Xuyang Peng proved the five finite cases of [TLCA 18](https://tlca.di.unito.it/opltlca/problem18.pdf). We checked his [paper](https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf) and [Lean proof](https://github.com/Galuisss/first-visit-trees-lean/tree/8f335ecae545302588613fbad64c0ca75cc20dc6) against the original open terms and capturing contexts.

[Read the comparison paper](output/pdf/trees.pdf) · [LaTeX](paper/trees.tex) · [Lean](verification/Comparison.lean) · [Original scope and limits](research/claims/C001.md) · [Download all LaTeX sources](https://raw.githubusercontent.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/main/output/TLCA-18-sources.zip) · [Build the papers](paper/README.md#build)

## Which Turing degrees can decidable X realize?

**We have an exact answer for every degree comparable with 0″.** The comparison uses all finite pairs, including open terms. A primitive recursive X suffices in each positive case.

- **At or below 0″**, exactly the degrees at or above 0′ occur. More generally, every degree computing 0′ and containing a difference of two sets enumerable in 0″ occurs.
- **At or above 0″**, a degree occurs exactly when it has a representative F enumerable in a set G with 0″ ≤ₜ G ≤ₜ F and G enumerable in 0″. These are the 2-REA degrees relative to 0″.

[Read the classification below 0″](output/pdf/tags.pdf) · [LaTeX](paper/tags.tex) · [Lean](verification/TLCA18.lean#L354) · [Review](reviews/tags.md) · [Replay](results/tags.json)

[Read the classification above 0″](output/pdf/cone.pdf) · [LaTeX](paper/cone.tex) · [Lean](verification/TLCA18.lean#L332) · [Review](reviews/cone.md) · [Replay](results/cone.json)

**The minimum is 0′ and the maximum is the fourth jump.** Every degree enumerable in and computing 0′ occurs. These include two incomparable degrees strictly between 0′ and 0″. One pair of closed programs per halting question gives the same lower bound for every X, even without decidability.

[Read the spectrum paper](output/pdf/spectrum.pdf) · [LaTeX](paper/spectrum.tex) · [Lean](verification/TLCA18.lean#L192) · [Review](reviews/spectrum.md) · [Replay](results/spectrum.json)

**Some degrees strictly between 0″ and 0‴ occur, and others cannot occur.** We construct an omitted degree even for enumerable X. The key restriction is on pairs without a weak head form. On those pairs disagreement is a difference of two sets enumerable in 0″. The full problem can decide that restricted comparison.

[Read the exclusion paper](output/pdf/projection.pdf) · [LaTeX](paper/projection.tex) · [Lean](verification/TLCA18.lean#L247) · [Review](reviews/projection.md) · [Replay](results/projection.json)

The numerical proof rewrites the necessary condition above 0″ using two successive enumerations. It gives at most one differing cell per row in the construction.

[Read the two-enumeration paper](output/pdf/enumerations.pdf) · [LaTeX](paper/enumerations.tex) · [Lean](verification/TLCA18.lean#L290) · [Review](reviews/enumerations.md) · [Replay](results/enumerations.json)

**The remaining question concerns degrees incomparable with 0″.** Any such degree that occurs must compute 0′ and bound another occurring degree incomparable with 0″ that contains a difference as above. The two degrees may coincide. The [new necessary condition](research/claims/C036.md) writes disagreement as the projection of a difference that disagreement itself can decide. We do not know if this suffices. [Exact question and plan](research/questions/Q003.md)

[Read the new projection paper](output/pdf/mixed.pdf) · [LaTeX](paper/mixed.tex) · [Lean](verification/TLCA18.lean#L423) · [Review](reviews/mixed.md) · [Replay](results/mixed.json)

## Earlier comparison results

**Many-one reductions.** One fixed primitive recursive set X of allowed arguments puts contextual equality strictly between Π₂-complete and Π₃-complete problems on **all finite term pairs**, including open terms. Comparing a closed program against two different constants asks opposite questions. With adaptive queries this example has Turing degree exactly 0″.

[Read the many-one paper](output/pdf/degrees.pdf) · [LaTeX](paper/degrees.tex) · [Lean](verification/TLCA18.lean#L128) · [Reviews](reviews/degrees-publication.md) · [Review package](docs/academic-review.md)

**Turing reductions.** Can a decidable X give a strict gap between 0″ and 0‴? **Yes.** Two choices even give incomparable degrees in this interval. For every Σ₃ set S computing 0″, one primitive recursive X gives the full equality problem the Turing degree of S. The full spectrum remains unclassified here.

[Read the Turing paper](output/pdf/turing.pdf) · [LaTeX](paper/turing.tex) · [Lean](verification/TLCA18.lean#L170) · [Reviews](reviews/turing.md) · [Clean replay for both papers](results/turing.json)

## Check the result

With Git, Python 3.11+ and [Lean 4.36.0](verification/lean-toolchain) on PATH, run from the repository root.

```sh
python3 scripts/check_formal.py
```

This fetches Peng’s pinned sources, builds the proofs, checks [exact axiom sets](verification/axioms.json) and replays the export with Lean and Nanoda. See [clean reproduction](docs/reproduction.md). Build all PDFs with `python3 paper/build_tex.py` and [Tectonic](paper/README.md).

## Papers and sources

| Read the PDF | Edit | Claims |
| --- | --- | --- |
| [Projecting contextual disagreement from pairs with a divergent term](output/pdf/mixed.pdf) | [LaTeX](paper/mixed.tex) | [C036](research/claims/C036.md) |
| [The degrees of relative strong activity below the second jump](output/pdf/tags.pdf) | [LaTeX](paper/tags.tex) | [C035](research/claims/C035.md) |
| [The Turing degrees of relative strong activity above the second jump](output/pdf/cone.pdf) | [LaTeX](paper/cone.tex) | [C034](research/claims/C034.md) |
| [Two relative enumerations for contextual disagreement](output/pdf/enumerations.pdf) | [LaTeX](paper/enumerations.tex) | [C033](research/claims/C033.md) |
| [An excluded Turing degree for contextual equality under relative strong activity](output/pdf/projection.pdf) | [LaTeX](paper/projection.tex) | [C031](research/claims/C031.md)–[C032](research/claims/C032.md) |
| [Sharp bounds and first-jump degrees for relative strong activity](output/pdf/spectrum.pdf) | [LaTeX](paper/spectrum.tex) | [C029](research/claims/C029.md)–[C030](research/claims/C030.md) |
| [An intermediate many-one degree for contextual equality](output/pdf/degrees.pdf) | [LaTeX](paper/degrees.tex) | [C025](research/claims/C025.md) |
| [Intermediate Turing degrees for contextual equality](output/pdf/turing.pdf) | [LaTeX](paper/turing.tex) | [C026](research/claims/C026.md)–[C028](research/claims/C028.md) |
| [The complexity of comparing lambda trees](output/pdf/trees.pdf) | [LaTeX](paper/trees.tex) | [C020–C024](research/claims/C020.md) |
| [Two fixed tests for relative strong activity](output/pdf/two-tests.pdf) | [LaTeX](paper/two-tests.tex) | [C003–C006](research/claims/C003.md) |
| [Which sets recover β-conversion?](output/pdf/classification.pdf) | [LaTeX](paper/classification.tex) | [C007–C009](research/claims/C007.md) |
| [The complexity of recovering β-conversion](output/pdf/boundaries.pdf) | [LaTeX](paper/boundaries.tex) | [C010–C011](research/claims/C010.md) |
| [When is one replacement enough?](output/pdf/sites.pdf) | [LaTeX](paper/sites.tex) | [C012](research/claims/C012.md) |
| [Which lambda theories are representable?](output/pdf/representation.pdf) | [LaTeX](paper/representation.tex) | [C013](research/claims/C013.md) |
| [A lower bound for every reduct](output/pdf/unification.pdf) | [LaTeX](paper/unification.tex) | [C014](research/claims/C014.md) |
| [A closed term for the diagonal search](output/pdf/realizer.pdf) | [LaTeX](paper/realizer.tex) | [C015](research/claims/C015.md) |
| [Closed programs for both directions](output/pdf/effective.pdf) | [LaTeX](paper/effective.tex) | [C016](research/claims/C016.md) |
| [Which programs recover β-conversion?](output/pdf/indices.pdf) | [LaTeX](paper/indices.tex) | [C017–C019](research/claims/C017.md) |

[Examples and earlier results](docs/guide.md) · [Sources](sources/README.md) · [Claim index](research/INDEX.md) · [State](STATE.md) · [PDF checks](results/papers.json)

AI-assisted research using the [frontier research template](https://github.com/mhenglein/frontier-research-template). Credit Peng for the original solution.
