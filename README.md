# TLCA 18 · Trees for contextual equivalence

**Can a tree capture each of the five ways to compare pure lambda terms in every context?** Yes. Xuyang Peng proved the five finite cases of [TLCA 18](https://tlca.di.unito.it/opltlca/problem18.pdf). We checked his [paper](https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf) and [Lean proof](https://github.com/Galuisss/first-visit-trees-lean/tree/8f335ecae545302588613fbad64c0ca75cc20dc6) against the original open terms and capturing contexts.

[Read the comparison paper](output/pdf/trees.pdf) · [LaTeX](paper/trees.tex) · [Lean](verification/Comparison.lean) · [Original scope and limits](research/claims/C001.md) · [Download all LaTeX sources](output/TLCA-18-sources.zip) · [Build the papers](paper/README.md#build)

## Which Turing degrees can decidable X realize?

**The full classification is now proved in Lean.** For the fourth observation, X specifies which arguments are allowed. The decision problem asks whether two finite terms give the same observation in every context. Free names may be captured. A Turing degree measures how hard this decision is when a computation can ask adaptive yes or no questions.

[Read the classification](output/pdf/hits.pdf) · [LaTeX](paper/hits.tex) · [Lean theorem](verification/TLCA18.lean#L461) · [Proof guide](research/claims/C037.md) · [Review](reviews/hits.md) · [Replay](results/hits.json)

A degree occurs exactly when it contains a set F with these three properties.

1. F computes the halting problem 0′.
2. F decides a relation U that is a difference of two sets enumerable using 0″, the halting problem relative to 0′.
3. F(i) holds exactly when some j satisfies U(i,j).

This includes degrees incomparable with 0″. We can choose X primitive recursive. Allowing any computably enumerable X gives the same spectrum. The proof repeats witnesses so that every infinite enumerable test of positions sees every witness. This avoids having to decide whether a test is finite.

### Can every attainable degree use one witness per positive input?

**No.** For one attainable degree, every presentation above has infinitely many inputs i with infinitely many witnesses j. This remains true if we replace F by any set of the same degree. The degree is incomparable with 0″ and lies strictly between 0′ and 0‴. It occurs for a primitive recursive X. The restriction concerns the numbers j in the presentation.

F can always find **one** witness on a positive input. Keeping only that witness can destroy the difference condition in step 2. For degrees comparable with 0″, every attainable degree does admit unique witnesses.

[Read the proof](output/pdf/witnesses.pdf) · [LaTeX](paper/witnesses.tex) · [Lean theorem](verification/WitnessSpectrum.lean#L58) · [Proof guide](research/claims/C038.md) · [Review](reviews/witnesses.md) · [Replay](results/witnesses.json)

### Do two witnesses per input suffice to separate the cases?

**Yes.** A [different degree](research/claims/C039.md) incomparable with 0″ has a presentation with at most two witnesses per input. No presentation of any representative of that degree has at most one witness per input. This settles [the finite-to-unique question](research/questions/Q004.md). The distinction between larger finite bounds remains open.

[Read the proof](output/pdf/two-witnesses.pdf) · [LaTeX](paper/two-witnesses.tex) · [Lean theorem](verification/TwoSpectrum.lean#L111) · [Claim](research/claims/C039.md) · [Review](reviews/two-witnesses.md) · [Replay](results/two-witnesses.json)

### Consequences and earlier results

- At or below 0″, exactly the degrees from 0′ to 0″ occur. Above 0″, exactly the [relative 2-REA degrees](research/claims/C034.md) occur. The maximum is the fourth jump.
- Strictly between 0″ and 0‴ there are [two incomparable examples](output/pdf/turing.pdf) and [a degree that cannot occur](output/pdf/projection.pdf).
- With [many-one reductions](output/pdf/degrees.pdf), one fixed primitive recursive X puts equality strictly between Π₂-complete and Π₃-complete problems on all finite pairs. This example has Turing degree 0″. See the [review package](docs/academic-review.md).
- Older articles describe the remaining questions at their dates. [C036](research/claims/C036.md) proves necessity and [C037](research/claims/C037.md) proves sufficiency.

## Check the result

With Git, Python 3.11+ and [Lean 4.36.0](verification/lean-toolchain) on PATH, run from the repository root.

```sh
python3 scripts/check_formal.py
```

This fetches Peng’s pinned sources, builds the proofs, checks [exact axiom sets](verification/axioms.json) and replays the export with Lean and Nanoda. See [clean reproduction](docs/reproduction.md). Build the classification paper with `python3 paper/build_tex.py hits` or all PDFs with `python3 paper/build_tex.py` and [Tectonic](paper/README.md).

## Papers and sources

| Read the PDF | Edit | Claims | Evidence |
| --- | --- | --- | --- |
| [Two witnesses do not always reduce to one at the same degree](output/pdf/two-witnesses.pdf) | [LaTeX](paper/two-witnesses.tex) | [C039](research/claims/C039.md) | [Lean](verification/TwoSpectrum.lean#L111) · [Review](reviews/two-witnesses.md) · [Replay](results/two-witnesses.json) · [PDF receipt](results/two-witnesses-paper.json) |
| [A degree of contextual equality that requires infinite witness sets](output/pdf/witnesses.pdf) | [LaTeX](paper/witnesses.tex) | [C038](research/claims/C038.md) | [Lean](verification/WitnessSpectrum.lean#L58) · [Review](reviews/witnesses.md) · [Replay](results/witnesses.json) |
| [The Turing degrees of contextual equality for relative strong activity](output/pdf/hits.pdf) | [LaTeX](paper/hits.tex) | [C037](research/claims/C037.md) | [Lean](verification/TLCA18.lean#L461) · [Review](reviews/hits.md) · [Replay](results/hits.json) |
| [Projecting contextual disagreement from pairs with a divergent term](output/pdf/mixed.pdf) | [LaTeX](paper/mixed.tex) | [C036](research/claims/C036.md) | [Lean](verification/TLCA18.lean#L425) · [Review](reviews/mixed.md) · [Replay](results/mixed.json) |
| [The degrees of relative strong activity below the second jump](output/pdf/tags.pdf) | [LaTeX](paper/tags.tex) | [C035](research/claims/C035.md) | [Lean](verification/TLCA18.lean#L356) · [Review](reviews/tags.md) · [Replay](results/tags.json) |
| [The Turing degrees of relative strong activity above the second jump](output/pdf/cone.pdf) | [LaTeX](paper/cone.tex) | [C034](research/claims/C034.md) | [Lean](verification/TLCA18.lean#L334) · [Review](reviews/cone.md) · [Replay](results/cone.json) |
| [Two relative enumerations for contextual disagreement](output/pdf/enumerations.pdf) | [LaTeX](paper/enumerations.tex) | [C033](research/claims/C033.md) | [Lean](verification/TLCA18.lean#L292) · [Review](reviews/enumerations.md) · [Replay](results/enumerations.json) |
| [An excluded Turing degree for contextual equality under relative strong activity](output/pdf/projection.pdf) | [LaTeX](paper/projection.tex) | [C031](research/claims/C031.md)–[C032](research/claims/C032.md) | [Lean](verification/TLCA18.lean#L249) · [Review](reviews/projection.md) · [Replay](results/projection.json) |
| [Sharp bounds and first-jump degrees for relative strong activity](output/pdf/spectrum.pdf) | [LaTeX](paper/spectrum.tex) | [C029](research/claims/C029.md)–[C030](research/claims/C030.md) | [Lean](verification/TLCA18.lean#L194) · [Review](reviews/spectrum.md) · [Replay](results/spectrum.json) |
| [An intermediate many-one degree for contextual equality](output/pdf/degrees.pdf) | [LaTeX](paper/degrees.tex) | [C025](research/claims/C025.md) | [Lean](verification/TLCA18.lean#L130) · [Review](reviews/degrees-publication.md) · [Replay](results/degrees.json) |
| [Intermediate Turing degrees for contextual equality](output/pdf/turing.pdf) | [LaTeX](paper/turing.tex) | [C026](research/claims/C026.md)–[C028](research/claims/C028.md) | [Lean](verification/TLCA18.lean#L172) · [Review](reviews/turing.md) · [Replay](results/turing.json) |
| [The complexity of comparing lambda trees](output/pdf/trees.pdf) | [LaTeX](paper/trees.tex) | [C020–C024](research/claims/C020.md) | [Lean](verification/Comparison.lean#L12) · [Review](reviews/trees.md) · [Replay](results/ber.json) |
| [Two fixed tests for relative strong activity](output/pdf/two-tests.pdf) | [LaTeX](paper/two-tests.tex) | [C003–C006](research/claims/C003.md) | [Lean](verification/Universal.lean) · [Review](reviews/universal.md) · [Replay](results/universal.json) |
| [Which sets recover β-conversion?](output/pdf/classification.pdf) | [LaTeX](paper/classification.tex) | [C007–C009](research/claims/C007.md) | [Lean](verification/TLCA18.lean#L87) · [Review](reviews/classification.md) · [Replay](results/classification.json) |
| [The complexity of recovering β-conversion](output/pdf/boundaries.pdf) | [LaTeX](paper/boundaries.tex) | [C010–C011](research/claims/C010.md) | [Lean](verification/Complexity.lean) · [Review](reviews/boundaries.md) · [Replay](results/boundaries.json) |
| [When is one replacement enough?](output/pdf/sites.pdf) | [LaTeX](paper/sites.tex) | [C012](research/claims/C012.md) | [Lean](verification/Branches.lean#L248) · [Review](reviews/sites.md) · [Replay](results/sites.json) |
| [Which lambda theories are representable?](output/pdf/representation.pdf) | [LaTeX](paper/representation.tex) | [C013](research/claims/C013.md) | [Lean](verification/Representation.lean#L116) · [Review](reviews/representation.md) · [Replay](results/representation.json) |
| [A lower bound for every reduct](output/pdf/unification.pdf) | [LaTeX](paper/unification.tex) | [C014](research/claims/C014.md) | [Lean](verification/ConsequencesX.lean#L121) · [Review](reviews/unify.md) · [Replay](results/unification.json) |
| [A closed term for the diagonal search](output/pdf/realizer.pdf) | [LaTeX](paper/realizer.tex) | [C015](research/claims/C015.md) | [Lean](verification/UnboundedSearch.lean#L144) · [Review](reviews/realizer.md) · [Replay](results/realizer.json) |
| [Closed programs for both directions](output/pdf/effective.pdf) | [LaTeX](paper/effective.tex) | [C016](research/claims/C016.md) | [Lean](verification/Effective.lean#L112) · [Review](reviews/effective.md) · [Replay](results/effective.json) |
| [Which programs recover β-conversion?](output/pdf/indices.pdf) | [LaTeX](paper/indices.tex) | [C017–C019](research/claims/C017.md) | [Lean](verification/TLCA18.lean#L110) · [Review](reviews/indices.md) · [Replay](results/indices.json) |

[How the classification developed](research/questions/Q003.md) · [Examples and earlier results](docs/guide.md) · [Sources](sources/README.md) · [Claim index](research/INDEX.md) · [State](STATE.md) · [PDF checks](results/papers.json)

AI-assisted research using the [frontier research template](https://github.com/mhenglein/frontier-research-template). Credit Peng for the original solution.
