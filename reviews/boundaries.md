# Review of recognition and complexity

**Later verification.** [C015](../research/claims/C015.md) now supplies the required representative in Lean. [C018](../research/claims/C018.md) and [C019](../research/claims/C019.md) verify the numerical interpretation in Lean. The review below describes the earlier revision.

13 December 2026. [Lean revision fdf6a58](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/fdf6a585828c53ae982f3deaacbff0114551a1b4), issues 15, 16 and 20. Independent AI-assisted readings and separate kernel checks.

## Adversarial analysis

A reader independently derived the upper quantifiers. For the matching bound they accepted the idea of protecting one equation per derivation system but required an exact self-application construction, genuine absence of a normal form on failed inputs, and a proof that enumerable tests yield decidable membership. These were material obligations. The final construction gives a fixed partial recursive search on codes, an expanding syntactic clock and variable tags. The generator builds syntax without running the term it names. A failed row leaves only a finite prefix of relevant tests. See [C011](../research/claims/C011.md).

## Reconstruction from the paper

A fresh reader read the original question and reconstructed the note without opening the formal proofs. They matched the clock argument and the upper bound, but judged the first version of the matching bound too compressed. In particular, explosion needs a strictly earlier premise. An enumeration of rules cannot assume a beta equality oracle. All possible edits must be checked in the false branch.

The revised [paper](../output/pdf/boundaries.pdf) now has a finite-stage appendix, states the numerical search, explains closure of a representative, and handles the program promise, time coding and both edit orientations. The reader accepted the revised proof using the standard external theorem. They asked whether the replacement should be Ω b. The definition uses the exact right endpoint Ω B. The text now makes both intermediate beta and relation steps explicit. It also records why the guarded terms cannot have a common reduct.

We corrected a source discrepancy. The web index returned the number 4.17 for the partial-function result. Direct inspection of revision 17052d6 gives 4.18 on page 51. Definition 1.4 and Theorem 1.5 on page 8 give the needed convention directly. The [source record](../sources/README.md#membership-and-complexity) pins the digest.

## Formal boundary

Both [the upper game](../verification/Upper.lean#L172) and [the totality reduction](../verification/Complexity.lean#L154) quantify over arbitrary Boolean functions. [Coding.reductionFor](../verification/Coding.lean#L102) assumes a closed term representing one explicit partial numerical search. [The search](../verification/Coding.lean#L79), [the derivation systems](../verification/Diagonal.lean#L83), their crucial [protection property](../verification/Diagonal.lean#L208), [the finite prefix argument](../verification/Diagonal.lean#L259), and both directions of [the encoding](../verification/Levels.lean#L206) are checked. The representation theorem, ordinary numerical hierarchy and program-index arguments remain mathematical steps outside Lean.

The [clean replay](../results/boundaries.json) reports formal PASS, gate PASS, 272 matching axiom reports and acceptance of all 4,246 declarations by both checkers. The template's INFRASTRUCTURE_ONLY field concerns an empty experiment manifest. There was no bounded search for completeness.

## Separate source and declaration review

A separate reader checked the original statement, pinned upstream definitions and all six Lean modules. They found no counterexample. They checked the arbitrary state type, open input scopes, finite path and cut certificates, ordinary beta steps, closed prefix witnesses, and the explicit representative hypothesis. They requested the numerical translation, fixed program template and bounded simulation be spelled out. These are now explicit in C011. The proof requires no computable choice of representatives from indices. U is a single fixed closed term.

The reviewer saw only the older replay evidence at the proof commit. The new receipt and review are added in the later documentation commit, so the proof commit being checked can itself be named. The integrator checked all proof-input hashes again against that receipt. The five rendered pages, 31 links and linked Lean declaration lines were checked separately. No claim of publication priority.
