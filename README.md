# TLCA 18 · Trees for contextual equivalence

**Can a tree capture each of the five ways to compare pure lambda terms in every context?** Yes. Xuyang Peng proved the five finite cases of [TLCA 18](https://tlca.di.unito.it/opltlca/problem18.pdf). We checked his [paper](https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf) and [Lean proof](https://github.com/Galuisss/first-visit-trees-lean/tree/8f335ecae545302588613fbad64c0ca75cc20dc6) against the original open terms and capturing contexts.

[Read the comparison paper](output/pdf/trees.pdf) · [LaTeX](paper/trees.tex) · [Lean](verification/Comparison.lean) · [Original scope and limits](research/claims/C001.md)

## How hard is comparison?

**New result.** One primitive recursive choice of the allowed arguments X makes agreement strictly harder than a Π₂-complete problem and strictly easier than a Π₃-complete problem under computable many-one reductions. The bounds cover **all pairs** of finite terms. A single closed program can ask opposite questions by changing its comparison partner.

[Read the proof and appendix](output/pdf/degrees.pdf) · [LaTeX](paper/degrees.tex) · [Lean theorem](verification/TLCA18.lean#L127) · [Review](reviews/degrees.md) · [Replay](results/degrees.json)

**[Open question](research/questions/Q001.md).** Can a decidable X also give a strict gap in *Turing* degrees? With adaptive oracle queries our example has the lower endpoint's degree. The full range of possible degrees is unknown here.

## Check the result

With Git, Python 3.11+ and [Lean 4.36.0](verification/lean-toolchain) on PATH, run from the repository root.

```sh
python3 scripts/check_formal.py
```

This fetches Peng’s pinned sources, builds the proofs, checks [exact axiom sets](verification/axioms.json) and replays the export with Lean and Nanoda. See [clean reproduction](docs/reproduction.md). Build all PDFs with `python3 paper/build_tex.py` and [Tectonic](paper/README.md).

## Papers and sources

| Read the PDF | Edit | Claims |
| --- | --- | --- |
| [An intermediate degree for contextual equality](output/pdf/degrees.pdf) | [LaTeX](paper/degrees.tex) | [C025](research/claims/C025.md) |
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
