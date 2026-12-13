# TLCA 18 verification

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

[Review](reviews/classification.md) and [replay](results/classification.json) cover the proof inputs at a49d229. No outstanding proof obligation for these statements. The remaining question about single replacements in [A004](research/approaches/A004.md) is separate. No priority claim.

Codex TLCA-18-classification, base 01eb1d5, releases the paths for issues 11–14 on integration. [Issue 11](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/11) records remote checks.

## Active follow-up

Codex TLCA-18-boundaries owns [A005](research/approaches/A005.md) from cd4c546. Issues 15–20. Goal active. [C010](research/claims/C010.md) excludes finite state recognition and gives one comparison. [C011](research/claims/C011.md) gives a Π₃-completeness proof. The matching lower bound uses the standard lambda-definability theorem outside Lean. Local Lean checks passed. Codex TLCA-18-exact took over the same paths at 9dd2cae. [Independent review](reviews/boundaries.md) and [clean combined replay](results/boundaries.json) passed. C010 and C011 released at integration. The next milestone is the literal edit hierarchy under issue 17 on codex/TLCA-18-sites. Keep each unresolved question distinct from [C007](research/claims/C007.md).

## Number of replacement sites

Codex TLCA-18-sites owns [C012](research/claims/C012.md) under issues 17 and 20 from fdf6a58 plus the integrated documentation at a008f0a. A single site works on R(X). In X itself, every positive threshold occurs and one decidable parameter has no finite bound. Only the latter relies on the outside lambda-definability step. [Combined replay](results/sites.json) and [review](reviews/sites.md) passed. Paths released to TLCA-18-represent at integration.

## Other theories

Codex TLCA-18-represent owns [C013](research/claims/C013.md) under issues 18 and 20 at bfef0a0 plus the reviewed integration at be85f9a. The three named theories are excluded for every X. The general criterion combines a subset of classes with a finite reduction graph test. [Review](reviews/representation.md) and [combined replay](results/representation.json) passed. Lean proves the uniform Boolean transformations. Their program interpretation is mathematical. Paths released to TLCA-18-unify at integration.
