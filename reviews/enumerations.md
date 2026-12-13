# Review of the projection equivalences

13 December 2026 · [C033](../research/claims/C033.md) · [manuscript](../paper/enumerations.tex) · [proof revision](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/6f5080795babc2ada959cc9b2db27581b159072f)

## Independent mathematical reading

A fresh internal AI reader saw the article without Lean and reconstructed the proof. Under B ≤ₜ F the reader recovered the death test, the join B ⊕ D, the first survivor, and the identity relating a tail query to a row answer and earlier deaths. In the reverse direction a finite prefix with correct positive answers and no contradicted zero gives precisely an accepting computation. This reading took the cited projection theorem as a premise. It found no failure of the equivalence.

The reader identified a real omission in the coding convention. Primitive recursive pairing and inverses alone do not state that removing the first element decreases the code. The revised text specifies the [Cantor pairing used in Lean](../verification/Numeric.lean#L10) and the bound on the tail. It now states explicitly that T tests final membership, the simulation uses the fixed G-oracle recognizer for F, and both the root and its arguments can be open. The abstract and Theorem 1.1 give both hypotheses. The article states what is unresolved off the cone and for sufficiency.

## Independent formal reading

A separate internal AI reviewer read the numerical definitions, proof dependencies, controls and exported Lean statements. The review covered both implications, the polarity of disagreement, the two adaptive reductions, and the treatment of arbitrary list codes, including malformed bits and empty prefixes. It also checked that the controls cover competing and absent witnesses and the fourth jump. The reader found no formal defect and requested explicit qualifications about non-strict steps, all list codes and the second-jump hypothesis. The paper includes these qualifications. This was a static review. Neither reading was external peer review.

## Verification

The integrator checked the definitions and revised claims against the formal statements. The [clean receipt](../results/enumerations.json) records 289 matching input hashes, 1,489 exact axiom lists and 7,092 declarations checked by Lean and Nanoda. No formal input changed during editing. The proof does not depend on a completeness bound for a finite search.

Tectonic 0.17.0 built the four-page article. The integrator inspected the rendered pages, including the candidate and finite-prefix formulas, and checked 25 internal links and 18 external annotations. All 12 addresses without fragments returned HTTP 200 or 206. All 13 GitHub fragments resolved. The [hash record](../results/papers.json) identifies the source and PDF.

The application is a necessary condition on disagreement. The numerical converse constructs a projection, with no assertion that a lambda parameter realizes that projection. [Q003](../research/questions/Q003.md) remains open.

A clean checkout of [b14e2f9](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/b14e2f9690392aa3a540a6b2e2f78e329db9cc79) regenerated the standalone source archive. Running `python3.12 paper/build_tex.py --cached` in its separate extraction reproduced all fifteen PDFs, 98 pages in total, byte for byte.
