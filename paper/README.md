# Editable papers

[Download all articles and build instructions](../output/TLCA-18-sources.zip) · [Publication review](../reviews/journal.md) · [Build evidence](../results/papers.json) · [Current C039 receipt](../results/two-witnesses-paper.json)

All articles use A4, 11 pt, Latin Modern and 3 cm margins. The spectrum and exclusion papers load their packages directly. The others use the [shared style](tlca18.sty). References are inline. No external figures or bibliography files are required. Xuyang Peng proved the [original five equivalences](../research/claims/C001.md). The papers here cover subsequent questions.

| Paper | Source | Read | Length | Proof pin |
| --- | --- | --- | --- | --- |
| Two witnesses do not always reduce to one at the same degree | [LaTeX](two-witnesses.tex) | [PDF](../output/pdf/two-witnesses.pdf) | 6 pages | 83ebaa59ee389888f6fc6f6b8e7b69f40d72aa8c |
| A degree of contextual equality that requires infinite witness sets | [LaTeX](witnesses.tex) | [PDF](../output/pdf/witnesses.pdf) | 9 pages | `53ce030` |
| The Turing degrees of contextual equality for relative strong activity | [LaTeX](hits.tex) | [PDF](../output/pdf/hits.pdf) | 15 pages | `7cf14b0` |
| Projecting contextual disagreement from pairs with a divergent term | [LaTeX](mixed.tex) | [PDF](../output/pdf/mixed.pdf) | 10 pages | `d901910` |
| The degrees of relative strong activity below the second jump | [LaTeX](tags.tex) | [PDF](../output/pdf/tags.pdf) | 10 pages | `1043423` |
| The Turing degrees of relative strong activity above the second jump | [LaTeX](cone.tex) | [PDF](../output/pdf/cone.pdf) | 11 pages | `0cbe141` |
| Two relative enumerations for contextual disagreement | [LaTeX](enumerations.tex) | [PDF](../output/pdf/enumerations.pdf) | 4 pages | `6f50807` |
| An excluded Turing degree for contextual equality under relative strong activity | [LaTeX](projection.tex) | [PDF](../output/pdf/projection.pdf) | 12 pages | `fde7f86` |
| Sharp bounds and first-jump degrees for relative strong activity | [LaTeX](spectrum.tex) | [PDF](../output/pdf/spectrum.pdf) | 7 pages | `b93c1be` |
| An intermediate many-one degree for contextual equality | [LaTeX](degrees.tex) | [PDF](../output/pdf/degrees.pdf) | 10 pages | `116bc17` |
| Intermediate Turing degrees for contextual equality | [LaTeX](turing.tex) | [PDF](../output/pdf/turing.pdf) | 9 pages | `116bc17` |
| The complexity of comparing lambda trees | [LaTeX](trees.tex) | [PDF](../output/pdf/trees.pdf) | 10 pages | `b614548` |
| Two fixed tests for relative strong activity | [LaTeX](two-tests.tex) | [PDF](../output/pdf/two-tests.pdf) | 5 pages | `bc932f4` |
| Which sets recover β-conversion? | [LaTeX](classification.tex) | [PDF](../output/pdf/classification.pdf) | 5 pages | `a49d229` |
| The complexity of recovering β-conversion | [LaTeX](boundaries.tex) | [PDF](../output/pdf/boundaries.pdf) | 6 pages | `fdf6a58` |
| When is one replacement enough? | [LaTeX](sites.tex) | [PDF](../output/pdf/sites.pdf) | 5 pages | `12a82d5` |
| Which lambda theories are representable? | [LaTeX](representation.tex) | [PDF](../output/pdf/representation.pdf) | 5 pages | `dc132e1` |
| A lower bound for every reduct | [LaTeX](unification.tex) | [PDF](../output/pdf/unification.pdf) | 4 pages | `b4b089d` |
| A closed term for the diagonal search | [LaTeX](realizer.tex) | [PDF](../output/pdf/realizer.pdf) | 5 pages | `ccc3fa4` |
| Closed programs for both directions | [LaTeX](effective.tex) | [PDF](../output/pdf/effective.pdf) | 4 pages | `fa6b41b` |
| Which programs recover β-conversion? | [LaTeX](indices.tex) | [PDF](../output/pdf/indices.pdf) | 7 pages | `5ce355d` |

## Build

From the repository root or the unpacked source archive, with Python 3.11+ and Tectonic 0.17.0 on PATH, run

```sh
python3 paper/build_tex.py
```

The [builder](build_tex.py) processes one file at a time. It checks for pages, overfull boxes, missing characters, undefined citations and unresolved references before replacing a PDF. It uses a fixed build date and a two-minute timeout per paper. To build only the comparison paper use `python3 paper/build_tex.py trees`. With the Tectonic packages already cached, add `--cached` to avoid network access. Tectonic downloads its packages on the first build. No system fonts are required. For matching hashes, use the same engine and TeX resources as the clean build.

In the repository, run `python3 paper/package.py` to rebuild the [standalone archive](../output/TLCA-18-sources.zip) from the articles, local style and builder. The [Lean check](../README.md#check-the-result) is independent of the PDF tools.

## Reading the claims

The earlier papers preserve their original proof boundaries. C015 supplies the closed numerical search used by C011 and C012. C016 supplies the closed programs for C013. C018–C019 verify numerical completeness in Lean for indices of parameters. C020–C024 concern comparisons of terms with fixed observations. In the comparison paper Lean proves the two finite-mismatch reductions in Appendix B. The label-reading algorithms of C023 are mathematical arguments. C025 proves a strict many-one gap. C026 verifies the Turing degree of that example in Lean. C027–C028 give the separate strict Turing result, including the oracle and finite-injury proofs. C029–C032 give sharp endpoints, further realizations and an excluded degree. C033 identifies the projection restriction above the second jump with the relative 2-REA condition on disagreement. C034–C035 classify the upper and lower cones. C036 gives a necessary condition for the entire spectrum. [C037](../research/claims/C037.md) proves the converse, including all incomparable degrees. [C038](../research/claims/C038.md) proves that one such degree requires infinitely many infinite witness sets. Its [proof and article review](../reviews/witnesses.md) identifies the exact local revisions. [C039](../research/claims/C039.md) proves that a different incomparable degree has a presentation with at most two witnesses per input but no presentation with at most one. Its [proof and article review](../reviews/two-witnesses.md) records the scope and remaining larger-width question. Earlier articles report the questions as they stood at their proof revisions. See the [review package](../docs/academic-review.md).

Update the LaTeX and its matching PDF together. Keep source and PDF links in the [main README](../README.md) and verify them on the public default branch before closing a publication task. The [previous ReportLab generators](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/tree/c8b17cd5ca5b0fb794cccc04802537f3dd3f7958/paper) remain in history. The LaTeX files are the editable sources for all current reading copies.
