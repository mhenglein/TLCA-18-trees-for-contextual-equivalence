# TLCA 18 verification

## Two witnesses on 15 December 2026

**Resolved.** [C039](research/claims/C039.md) answers [#92](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/92) and [Q004](research/questions/Q004.md) negatively. One attainable degree incomparable with 0″ admits a numerical presentation with at most two hits per row. No change of representative and graph gives at most one. A primitive recursive X realizes it on all finite pairs.

[Argument](notes/2026-12-15-two-witnesses.md) · [Lean](verification/TwoSpectrum.lean#L111) · [Internal review](reviews/two-witnesses.md) · [Evidence](results/two-witnesses.json) · [Hosted replay](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/actions/runs/49440236977)

Proof revision `d59dc8dc4399b9ada5b8d3da7e9a5ac2fdf68c83` passed 2,452 exact axiom audits and both kernel replays of 8,625 declarations. Codex TLCA-18-two-1215 releases [A025](research/approaches/A025.md) and its scoped paths at handoff on `codex/tlca-18-two-1215`. The integrated proof sources match the [hosted replay](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/actions/runs/49440236977).

## Numerical witnesses on 14 December 2026

**Solved locally.** [C038](research/claims/C038.md) answers [#82](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/82) and [#79](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/79) negatively. One attainable degree incomparable with 0″, strictly between 0′ and 0‴, requires infinitely many infinite rows in every [C037](research/claims/C037.md) presentation at that degree. No difference over 0″ has that degree. The same primitive recursive X gives both adaptive reductions, with a primitive recursive map to disagreement on closed pairs. Every attainable degree comparable with 0″ admits unique witnesses.

[Paper](output/pdf/witnesses.pdf) · [LaTeX](paper/witnesses.tex) · [Lean theorem](verification/WitnessSpectrum.lean#L58) · [Ordinary proof](notes/2026-12-14-witnesses.md) · [Review](reviews/witnesses.md) · [Replay](results/witnesses.json)

Proof revision `53ce0304eeac4284642afe94cfee25f4f76b209a` passed all 2,310 exact axiom checks and both kernel replays of 8,309 declarations. The [standalone archive](output/TLCA-18-sources.zip) at `f2ebf71a0a76d30021d0051d8469f6903241a39c` reproduced all 20 PDFs. The separate modification allowing an arbitrary extra enumerable disjunct on output has an ordinary proof only. Public integration has not been performed. Codex TLCA-18-witnesses releases [A024](research/approaches/A024.md) and the associated files at handoff on `codex/tlca-18-20261214`, based on `e9faef1a8ef2cf42140e92d07c1deede8b4e1219`.

The finite versus unique question [Q004](research/questions/Q004.md) was subsequently resolved by [C039](research/claims/C039.md). [Q002](research/questions/Q002.md) concerns the earlier token construction.

## Full spectrum on 13 December 2026

[Q003](research/questions/Q003.md) is resolved. [C037](research/claims/C037.md) proves the numerical characterization on all finite pairs, including open terms and capturing contexts. A degree occurs exactly when it contains a set F computing 0′ which is the projection of an F-computable difference of two sets enumerable in 0″. This includes degrees incomparable with 0″. The same spectrum occurs for primitive recursive, decidable and c.e. choices of X.

[Paper](output/pdf/hits.pdf) · [LaTeX](paper/hits.tex) · [Adaptive statements](verification/TLCA18.lean#L438) · [Review](reviews/hits.md) · [Replay](results/hits.json) · [Public integration and exact main SHA](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/89)

The [proof revision](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/7cf14b06d327c78af4ca11337ed4e9e2a32b1f64) passed 1,953 exact axiom checks. Lean and Nanoda checked 7,768 declarations. Codex TLCA-18-hits releases [A014](research/approaches/A014.md), [A023](research/approaches/A023.md) and the combined publication on integration. The program and coloring workers released their paths. The unfinished filter draft is preserved in the colors worktree. The checked replacement is [HitSplit](verification/HitSplit.lean). Xuyang Peng gets credit for the five original finite tree theorems.

**Follow-ups open at that date.** The [unique witness question](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/79) and [bounded witness question](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/82) are independent refinements. [Q002](research/questions/Q002.md) concerns a different token construction. No proof or publication depends on these questions.

## Previous integrations

[6045ebf](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/6045ebfbd1237e348f53d5361fbc48e61bae38df) integrated C036. Anonymous downloads of all 18 PDFs and sources matched. The [review](reviews/mixed.md) records the reservations about the earlier drafts and the final revisions.

[C036](research/claims/C036.md) proves necessity for every degree. Disagreement F is a projection of a difference over 0″ that F decides. This holds for every enumerable parameter. At [d901910](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/d901910cecaedd874d20a1c0b979037137c89149) all 1,816 axiom comparisons passed. Both kernels checked 7,581 declarations.

[Paper](output/pdf/mixed.pdf) · [LaTeX](paper/mixed.tex) · [Adaptive statement](verification/TLCA18.lean#L425) · [Review](reviews/mixed.md) · [Replay](results/mixed.json) · [Public integration](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/85)

At that point Q003 was open in the incomparable case. Codex TLCA-18-mixed released [A022](research/approaches/A022.md) on integration. The [stage example](notes/2026-12-13-stage-cost.md) concerns the supplied enumerations only.

[11f77aa](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/11f77aafceaebf42a9cdd3bc1523b7747248845c) integrated C035 and the historical inventory. Both public checks passed.

[C035](research/claims/C035.md) classifies the lower cone of 0″. Every degree from 0′ to 0″ occurs, including both endpoints. More generally each degree computing 0′ and represented by a difference of two sets enumerable in 0″ occurs. At [1043423](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/10434232b1dd799a89e9cc441d4edebbd6e1edfe) all 1,774 axiom checks passed. Both kernels verified 7,517 declarations. Together with C034 this classifies every degree comparable with 0″.

[Paper](output/pdf/tags.pdf) · [LaTeX](paper/tags.tex) · [Adaptive statements](verification/TLCA18.lean#L356) · [Review](reviews/tags.md) · [Replay](results/tags.json) · [Public integration](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/81)

Codex TLCA-18-tags released [A021](research/approaches/A021.md) and Codex TLCA-18-inventory released its [inventory](reviews/local-inventory.md). All three historical Lean files and nine journal variants remain in their original worktrees. The inventory includes the local delayed clock repair. It is outside the published proof.

[012c0a5](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/012c0a5f38f3a8c836d346f6a4d505c56c1599cb) integrated C034. Both public checks passed.

[C034](research/claims/C034.md) proves an exact classification of the degrees computing 0″. They occur for decidable X precisely when they are 2-REA relative to 0″. The proof gives a primitive recursive realization. At [0cbe141](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/0cbe141ca01f3207a39e2e40e65f0a167b8e7f79) the 1,647 axiom checks passed. Both kernels verified 7,325 declarations.

[Paper](output/pdf/cone.pdf) · [LaTeX](paper/cone.tex) · [Adaptive statements](verification/TLCA18.lean#L320) · [Review](reviews/cone.md) · [Replay](results/cone.json) · [Public integration](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/76)

Codex TLCA-18-series released [A020](research/approaches/A020.md). The data and simulation workers released their paths.

[f56064b](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/f56064b9fe790127e8769f5fd855c39a4fc6fde1) integrated [C033](research/claims/C033.md), the necessary numerical condition and two equivalent forms on this cone.

The first journal edition is [0768c99](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/0768c99da234574e905c08f853c3d6072da85fe6). Rebuilding the standalone archive at [578ec2b](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/578ec2b6fbe0ce62a2e3a765b3a1365c667adfe3) reproduced all fourteen PDFs.

[The exclusion milestone](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/6fe08140576c045d51fd2e63017d821ee700740b) is on main. Both GitHub checks passed. [A018](research/approaches/A018.md) covers the journal edition of all fourteen articles. The [source archive](output/TLCA-18-sources.zip), [review](reviews/journal.md) and [hashes](results/papers.json) accompany the [paper index](paper/README.md). The publication changes leave the proof inputs and scope unchanged. On integration the three publication worktrees release their paths. [Issue 66](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/66) records the public revision and readback.

[C031](research/claims/C031.md) gives a necessary condition by projecting disagreement on pairs without a weak head reduct. [C032](research/claims/C032.md) excludes one degree strictly between 0″ and 0‴ even for c.e. parameters. Thus the two outer bounds do not suffice. The proof at [fde7f86](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/fde7f862928ac19a1add2e0fae9e87e35dbf7f94) passed all 1,445 axiom checks. Lean and Nanoda accepted 7,023 declarations.

[Paper](output/pdf/projection.pdf) · [LaTeX](paper/projection.tex) · [Adaptive statements](verification/TLCA18.lean#L249) · [Review](reviews/projection.md) · [Replay](results/projection.json) · [Integration](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/70)

The full spectrum was then open. [C029](research/claims/C029.md) gives the least and greatest degrees, 0′ and the fourth jump. [C030](research/claims/C030.md) realizes every degree enumerable in and computing 0′. This includes two incomparable examples between the first two jumps. The full proof on [b93c1be](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/b93c1be31bacfb1431916c5c6ef7b7f5688da816) passed 1,294 exact axiom checks and both kernels accepted 6,774 declarations.

[Paper](output/pdf/spectrum.pdf) · [LaTeX](paper/spectrum.tex) · [Adaptive statements](verification/TLCA18.lean#L194) · [Review](reviews/spectrum.md) · [Replay](results/spectrum.json) · [Public integration and hashes](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/67)

Codex TLCA-18-exclusion and TLCA-18-dark released A016 and A017 and their review paths. The same integrator then retained [A014](research/approaches/A014.md) and [issue 61](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/61). The [single surviving witness](notes/2026-12-13-projections.md) addresses the numerical question. The later C034 provided a realization for this cone. [Q002](research/questions/Q002.md) remains independent.

## Earlier results on 13 December 2026

**Yes for Turing degrees.** [Q001](research/questions/Q001.md) is resolved. For every Σ₃ set S computing 0″, [C028](research/claims/C028.md) constructs a primitive recursive parameter whose full equality problem has the Turing degree of S. [C026](research/claims/C026.md) supplies adaptive machines and jumps. [C027](research/claims/C027.md) gives the relativized finite-injury proof. Two parameters give incomparable degrees strictly between 0″ and 0‴. This concerns item 4 of Peng’s five representations.

[Turing paper](output/pdf/turing.pdf) · [LaTeX](paper/turing.tex) · [Lean](verification/TLCA18.lean#L172) · [Reviews](reviews/turing.md) · [Combined replay](results/turing.json)

The clean proof revision 116bc17 passed 1,205 exact axiom checks and both kernels accepted 6,638 declarations. At that revision [all twelve papers](paper/README.md) had editable sources and matching PDFs. [Issue 50](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/50) records the public integration and verification. Codex TLCA-18-turing releases all paths under issues 50–60 on integration. The superseded local priority experiment remains separate. See [A013](research/approaches/A013.md).

## Earlier many-one theorem and academic revision

**Yes for computable many-one degrees.** [C025](research/claims/C025.md) gives a single primitive recursive X whose relative strong-activity agreement on all finite open pairs is strictly between Π₂-complete and Π₃-complete. Both polarities have Π₃ definitions. The comparison with Ω asks a Π₂-complete question. Comparing the same term with Ω I asks its complement.

[Paper](output/pdf/degrees.pdf) · [LaTeX](paper/degrees.tex) · [Lean](verification/TLCA18.lean#L130) · [Review and objections](reviews/degrees.md) · [Replay](results/degrees.json) · [Cleanup](results/retirement.json)

The clean proof revision f76d619 passed 1,066 exact axiom checks. Lean and Nanoda accepted 6,230 declarations. That edition had eleven papers. Codex TLCA-18-degrees releases the paths for issues 42–49 on integration. [Issue 42](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/42) and [issue 46](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/46) record the public revision and readback.

[The revised paper](output/pdf/degrees.pdf) includes both endpoint proofs, a statement of the finite scope and a link to the exact 0″ degree of its middle example. See the [fresh review](reviews/degrees-publication.md) and [venue recommendation](docs/academic-review.md).

**At this stage** the full spectrum was unclassified. [Q002](research/questions/Q002.md) concerns finite support in the earlier token construction only.

## Previous comparison results

[The comparison paper](output/pdf/trees.pdf) and [editable source](paper/trees.tex) cover [C020](research/claims/C020.md)–[C024](research/claims/C024.md). Literal Berarducci equality, top contextual equality and the empty parameter are Π₃-complete. Strong, head and singleton identity agreement are Π₄-complete. One primitive recursive parameter yields Π₂-complete agreement. All are comparisons of terms with the observation held fixed. The [label-reading argument](research/claims/C023.md) uses ordinary oracle mathematics beyond the Lean reductions.

[Independent readings](reviews/trees.md) and [clean replay](results/ber.json) cover b614548. The first [ten LaTeX papers](paper/README.md) and their PDFs were checked separately in [the publication record](results/papers.json). Codex TLCA-18-ber at base 9202e04 releases the paths for issues 29–41 at integration. [Issue 29](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/29) and [issue 41](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/41) record the public revision and remote checks.

## Original question

**Existing result.** Xuyang Peng’s first-visit trees cover all five observations on finite open pure terms. See [C001](research/claims/C001.md). [C002](research/claims/C002.md) separates infinite targets from infinite inputs and names the external results needed for strong convergence.

- [Clean reproduction](results/README.md) at 12b50d3. Infrastructure and formal checks passed. No experiments registered.
- [Review](reviews/README.md) records two independent readings and the remaining qualification about arbitrary X. No unmet obligation identified for the original finite question.
- The [preliminary route](research/approaches/A001.md) was abandoned before implementation. No original solution or publication priority claimed.

Codex TLCA-18-verification integrated the verification records from base da98e99. The [integration issue](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/5) records the final main SHA, remote checks and path release.

## Subsequent follow-up

[A003](research/approaches/A003.md) establishes two fixed criteria and their limits for finite terms, using Peng's framework. See the [paper](output/pdf/two-tests.pdf), [review](reviews/universal.md) and [clean verification](results/universal.json) of bc932f4. The additional proofs cover open inputs and arbitrary finite contexts. No priority claim or change to the original audit.

Codex TLCA-18-universal, base 03f605b, releases the paths for issues 6–10 at integration. See [issue 6](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/6) for the remote check record. One further question is which syntactic restrictions beyond the size bound still prevent a fixed set from detecting beta conversion.

## Exact classification of X

[The theorem](research/claims/C007.md) answers the finite recovery question. Return and separation by disjoint subterm replacements are necessary and sufficient. They work for relative strong activity and for direct reachability. See [persistent subterms](research/claims/C008.md), [limits of finite queries](research/claims/C009.md) and the [four-page paper](output/pdf/classification.pdf).

[Review](reviews/classification.md) and [replay](results/classification.json) cover the proof inputs at a49d229. No outstanding proof obligation for these statements. The later [C012](research/claims/C012.md) settles the separate question about single replacements in [A004](research/approaches/A004.md). No priority claim.

Codex TLCA-18-classification, base 01eb1d5, releases the paths for issues 11–14 on integration. [Issue 11](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/11) records remote checks.

## Membership and complexity

Codex TLCA-18-boundaries started [A005](research/approaches/A005.md) at cd4c546, issues 15–20. [C010](research/claims/C010.md) excludes finite state recognition and gives one comparison. [C011](research/claims/C011.md) gives a Π₃-completeness proof. The original matching lower bound uses the standard lambda-definability theorem. C015 now supplies its required instance directly in Lean. Local Lean checks passed. Codex TLCA-18-exact took over the same paths at 9dd2cae. [Independent review](reviews/boundaries.md) and [clean combined replay](results/boundaries.json) passed. C010 and C011 released at integration.

## Number of replacement sites

Codex TLCA-18-sites checked [C012](research/claims/C012.md) under issues 17 and 20 from fdf6a58 plus the integrated documentation at a008f0a. A single site works on R(X). In X itself, every positive threshold occurs and one decidable parameter has no finite bound. The latter uses the closed term now constructed in C015. [Combined replay](results/sites.json) and [review](reviews/sites.md) passed. Paths released to TLCA-18-represent at integration.

## Other theories

Codex TLCA-18-represent checked [C013](research/claims/C013.md) under issues 18 and 20 at bfef0a0 plus the reviewed integration at be85f9a. The three named theories are excluded for every X. The general criterion combines a subset of classes with a finite reduction graph test. [Review](reviews/representation.md) and [combined replay](results/representation.json) passed. Lean proves the uniform Boolean transformations. The original program interpretation is mathematical. C016 now supplies a closed-program version in Lean. Paths released to TLCA-18-unify at integration.

## Lean simplification

Codex TLCA-18-unify checked [C014](research/claims/C014.md) under issues 19 and 20 from d49080c with the reviewed documentation at 94827a4. [One simulation](verification/Simulation.lean) proves both uses. The [new consequence](verification/ConsequencesX.lean#L121) gives a member with only large nonnormal reducts for each bound. [Combined replay](results/unification.json) and [type comparison](reviews/unify.md) cover the earlier results. Specialized theorem statements are preserved. Direct constructor matching may need adjustment.

## Direct representation of the diagonal search

Codex TLCA-18-realizer from c25aadc with documentation at 521f3f6 proved [C015](research/claims/C015.md) under issues 20 and 21. [One closed term](verification/UnboundedSearch.lean#L144) suffices for both C011 and C012. [Combined replay](results/realizer.json) and [review](reviews/realizer.md) record the exact boundary. At that revision the numerical hierarchy and program indexing still used ordinary mathematical arguments. Shared paths transfer to Codex TLCA-18-effective for the closed-program version of C013 under issue 22.

## Closed program criterion and conclusion

Codex TLCA-18-effective from ccc3fa4 proved [C016](research/claims/C016.md) under issues 20 and 22. Both transformations in C013 preserve witnesses in the stated model of closed programs. This is an existence criterion. It does not decide representability of a given theory. See the [addendum](output/pdf/effective.pdf), [combined clean replay](results/effective.json) and [review](reviews/effective.md).

All five investigations in [A005](research/approaches/A005.md) are complete for finite open terms with capturing contexts. The earlier proofs still apply. C015 and C016 strengthen their formal support. The subsequent numerical proof below strengthens the index interpretation. The named tree conventions still use the cited mathematical definitions. No priority claim. Shared paths for issues 20–22 release on integration. [Issue 20](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/20) records the final main revision and remote checks.

## Numerical completeness in Lean

Codex TLCA-18-indices from 915700d, [A006](research/approaches/A006.md), issues 23–28. [One application](research/claims/C017.md) simplifies the separation test. [C018](research/claims/C018.md) proves Π₃-completeness for deciding indices, computably enumerable parameters and primitive recursive syntax. [C019](research/claims/C019.md) proves Π₂-completeness of return on deciding indices. The [end-to-end theorem](verification/TLCA18.lean#L110) has no program-model or representability hypothesis. It includes open inputs and capture. [Kleene.lean](verification/Kleene.lean#L234) proves equivalence between enumerable single-valued graphs and the closure definition of partial recursive functions.

The [paper](output/pdf/indices.pdf), [review](reviews/indices.md) and [clean replay](results/indices.json) describe the verified scope at 5ce355d. The single-search proof replaced the unfinished stack interpreter. That draft is excluded. No priority claim. All paths for issues 23–28 release at integration. [Issue 23](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/23) records the final main revision and remote checks.
