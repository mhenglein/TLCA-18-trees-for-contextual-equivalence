# Editable papers

Each document is a complete LaTeX source with inline references and links to the exact proofs used. Each of the spectrum and projection articles uses standard LaTeX with Latin Modern. The earlier papers use the [shared style](tlca18.sty). These papers use no external figures or bibliography files. Xuyang Peng proved the [original five equivalences](../research/claims/C001.md). The papers here cover subsequent questions.

| Paper | Source | Read | Length | Proof pin |
| --- | --- | --- | --- | --- |
| An excluded Turing degree for contextual equality under relative strong activity | [LaTeX](projection.tex) | [PDF](../output/pdf/projection.pdf) | 11 pages | `fde7f86` |
| Sharp bounds and first-jump degrees for relative strong activity | [LaTeX](spectrum.tex) | [PDF](../output/pdf/spectrum.pdf) | 7 pages | `b93c1be` |
| An intermediate many-one degree for contextual equality | [LaTeX](degrees.tex) | [PDF](../output/pdf/degrees.pdf) | 4 pages, 4 appendices and references | `116bc17` |
| Intermediate Turing degrees for contextual equality | [LaTeX](turing.tex) | [PDF](../output/pdf/turing.pdf) | 6 pages and appendix | `116bc17` |
| The complexity of comparing lambda trees | [LaTeX](trees.tex) | [PDF](../output/pdf/trees.pdf) | 4 pages and 4 appendices | `b614548` |
| Two fixed tests for relative strong activity | [LaTeX](two-tests.tex) | [PDF](../output/pdf/two-tests.pdf) | 4 pages | `bc932f4` |
| Which sets recover β-conversion? | [LaTeX](classification.tex) | [PDF](../output/pdf/classification.pdf) | 4 pages | `a49d229` |
| The complexity of recovering β-conversion | [LaTeX](boundaries.tex) | [PDF](../output/pdf/boundaries.pdf) | 4 pages and appendix | `fdf6a58` |
| When is one replacement enough? | [LaTeX](sites.tex) | [PDF](../output/pdf/sites.pdf) | 3 pages | `12a82d5` |
| Which lambda theories are representable? | [LaTeX](representation.tex) | [PDF](../output/pdf/representation.pdf) | 4 pages | `dc132e1` |
| A lower bound for every reduct | [LaTeX](unification.tex) | [PDF](../output/pdf/unification.pdf) | 2 pages | `b4b089d` |
| A closed term for the diagonal search | [LaTeX](realizer.tex) | [PDF](../output/pdf/realizer.pdf) | 4 pages | `ccc3fa4` |
| Closed programs for both directions | [LaTeX](effective.tex) | [PDF](../output/pdf/effective.pdf) | 2 pages | `fa6b41b` |
| Which programs recover β-conversion? | [LaTeX](indices.tex) | [PDF](../output/pdf/indices.pdf) | 4 pages and appendix | `5ce355d` |

## Build

From the repository root with Python 3.11+, Tectonic 0.17.0, Georgia and Arial available, run

```sh
python3 paper/build_tex.py
```

The [builder](build_tex.py) processes one file at a time. It checks for pages, overfull boxes, missing characters, undefined citations and unresolved references before replacing a PDF. It uses a fixed build date and a two-minute timeout per paper. To build only the comparison paper use `python3 paper/build_tex.py trees`. With the Tectonic packages already cached, add `--cached` to avoid network access. Alternatively, run `tectonic --outdir ../output/pdf trees.tex` from this folder.

For the two latest papers, run `python3 paper/build_tex.py spectrum projection`. They need no system fonts. The older papers use standard macOS fonts. Other systems can use the same fonts if installed. Latin Modern is the fallback. Line breaks and file hashes may vary with the fonts and engine. The [Lean check](../README.md#check-the-result) is independent of the PDF tools.

## Reading the claims

The earlier papers preserve their original proof boundaries. C015 supplies the closed numerical search used by C011 and C012. C016 supplies the closed programs for C013. C018–C019 verify numerical completeness in Lean for indices of parameters. C020–C024 concern comparisons of terms with fixed observations. In the comparison paper Lean proves the two finite-mismatch reductions on page 6. The label-reading algorithms of C023 are mathematical arguments. C025 proves a strict many-one gap. C026 verifies the Turing degree of that example in Lean. C027–C028 give the separate strict Turing result, including the oracle and finite-injury proofs. See the [review package](../docs/academic-review.md).

Update the LaTeX and its matching PDF together. Keep source and PDF links in the [main README](../README.md) and verify them on the public default branch before closing a publication task. The [previous ReportLab generators](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/tree/c8b17cd5ca5b0fb794cccc04802537f3dd3f7958/paper) remain in history. The LaTeX files are the editable sources for all current reading copies.
