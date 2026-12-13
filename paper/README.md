# Two fixed tests for relative strong activity

[Read the four-page note](../output/pdf/two-tests.pdf). Proof links point to the checked source revision. [Source notes](../sources/README.md#fixed-observations) explain the earlier use of pairs.

Run `python3 paper/build.py` from the repository root with ReportLab 4.4.9. The script reads Georgia.ttf, Arial.ttf, Arial Bold.ttf and Times New Roman.ttf from /System/Library/Fonts/Supplemental. On other systems pass a folder containing the same fonts as the first argument. The [proof check](../README.md#check-the-result) needs no PDF tools or fonts.

## Which sets recover beta conversion?

[Classification paper](../output/pdf/classification.pdf) · [Proof and scope](../research/claims/C007.md). Build with `python3 paper/classification.py` using the fonts above. It is independent of the earlier paper build.
