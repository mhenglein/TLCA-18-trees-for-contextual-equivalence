# Two fixed tests for relative strong activity

[Read the four-page note](../output/pdf/two-tests.pdf). Proof links point to the checked source revision. [Source notes](../sources/README.md#fixed-observations) explain the earlier use of pairs.

Run `python3 paper/build.py` from the repository root with ReportLab 4.4.9. The script reads Georgia.ttf, Arial.ttf, Arial Bold.ttf and Times New Roman.ttf from /System/Library/Fonts/Supplemental. On other systems pass a folder containing the same fonts as the first argument. The [proof check](../README.md#check-the-result) needs no PDF tools or fonts.

## Which sets recover beta conversion?

[Classification paper](../output/pdf/classification.pdf) · [Proof and scope](../research/claims/C007.md). Build with `python3 paper/classification.py` using the fonts above. It is independent of the earlier paper build.

## The complexity of recovering beta conversion

[Four pages and appendix](../output/pdf/boundaries.pdf) · [Finite recognition](../research/claims/C010.md) · [Full proof and formal scope](../research/claims/C011.md). Run `python3 paper/boundaries.py` with the same fonts. The proof links are pinned to fdf6a58.

## When is one replacement enough?

[Three-page note](../output/pdf/sites.pdf) · [Proof](../research/claims/C012.md). Use `python3 paper/sites.py` with the same fonts. The links to its Lean statements are pinned at 12a82d5.

## Which lambda theories are representable?

[Four-page note](../output/pdf/representation.pdf) · [Proof](../research/claims/C013.md). Run `python3 paper/representation.py` with the same fonts. The links to the local Lean statements are pinned at dc132e1. The last page gives the capture argument and specifies the two programs.

## A lower bound for every reduct

[Two-page note](../output/pdf/unification.pdf) · [Proof](../research/claims/C014.md). Run `python3 paper/unification.py` with the same fonts. Links to the local Lean statements are pinned at b4b089d.

## A closed term for the diagonal search

[Four-page note](../output/pdf/realizer.pdf) · [Proof](../research/claims/C015.md). Run `python3 paper/realizer.py` with the same fonts. The pinned proofs at ccc3fa4 discharge the representation premise in the earlier complexity and replacement papers. Those earlier PDFs describe the proof boundary at their own revisions.

## Closed programs for both directions

[Two-page addendum](../output/pdf/effective.pdf) · [Proof](../research/claims/C016.md). Run `python3 paper/effective.py` with the same fonts. Links point to the criterion and transformations at fa6b41b. Read this after the representation and closed-term papers.

## Which programs recover beta conversion?

[Four pages and appendix](../output/pdf/indices.pdf) · [Application test](../research/claims/C017.md) · [Numerical completeness](../research/claims/C018.md) · [Return](../research/claims/C019.md). Run `python3 paper/indices.py` with the same fonts. Lean links are pinned to 5ce355d. This note uses the earlier classification, diagonal construction and closed representative. It supplies the computability proof omitted from the earlier papers.
