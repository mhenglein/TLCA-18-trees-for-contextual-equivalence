# A pure projection with one divergent operand

13 December 2026 · [Issue 86](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/86) · [Claim](../research/claims/C036.md) · [Article](../paper/mixed.tex) · [Proof revision](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/d901910cecaedd874d20a1c0b979037137c89149) · [Replay](../results/mixed.json)

Two independent internal AI readers looked at the paper and at the formal proof separately. Neither edited the proof or ran a build. There has been no external peer review.

## Reading the Lean statements

The formal reader accepted the implication subject to the scope and replay qualifications below. They checked the orientation of [split and projects](../verification/MixedProjection.lean#L10), including both coordinates of the encoded pair and the context index. [witnessCost](../verification/MixedCost.lean#L41) is a difference of two sets enumerable in 0″. [witnessDecision](../verification/MixedCost.lean#L47) decides this difference from the disagreement oracle. The proof uses the universal lower bound for 0′.

The reader checked arbitrary finite named contexts with capture, the treatment of the two substitution environments when a suspended argument is copied, and the finite support used for trial enumeration. They checked the rejecting family and [empty parameter controls](../verification/MixedControls.lean#L19). The [general theorem](../verification/MixedProjection.lean#L35) assumes an enumeration of X. The [adaptive specialization](../verification/TLCA18.lean#L425) takes a total computable Boolean test. The proof gives neither the reduction from F to the witness relation nor a decision of 0″ from F. It does not settle whether this numerical criterion is strictly stronger on degrees.

## Reading the paper from the original sheet

The paper reader initially withheld acceptance. They found no counterexample, but wanted precise conventions for indexed insertion, an explicit supply lemma, derivations for the paired computation and separate entry and cancellation algorithms. They asked why full beta reduction cannot defeat the infinite search, and how the c.e. and decidable statements correspond.

The revised text gives the target grammar and its induction, de Bruijn substitution, the two plugging conventions, the rule for supplying arguments, the scope condition, and the exchange proof for a variable used repeatedly. The simulation is of weak head steps. It uses factorization to rule out a full beta path to a top form when the weak head computation has arbitrarily late root contractions. The enumeration of cancellation certificates is independent of the entry search. Both statements on X are identified in §6.

The question here is about degrees of the fourth observation. We rely on Peng's published definitions and finite results. The paper does not claim a new solution of the original five-tree problem or prove a transfinite theorem.

**Second reading and adjudication.** The same paper reader found the revised result credible as a partial result using the cited theorems. They still considered the simulation, exchange and composition details insufficient for an independent proof. The reader did not check the prior articles or the Lean files. I checked these objections against the proof and edited the text further.

- There is no closure premise for related lifted substitutions. In the two binder cases the lifted substitution is followed by instantiation. [closeBody](../verification/DivergentClosure.lean#L54) replaces that composite by a fresh head and the old environment. The [case analysis](../verification/MixedInert.lean#L44) uses exactly these premises. Scope extends at a binder by applying the previous scope property to the enlarged context. The empty and extension cases now appear explicitly.
- §3 now calculates the two-stage substitution that proves agreement when used as arguments, and spells out both steps of [induction on a successful list](../verification/MixedInert.lean#L124). §2 states the finite factorization results used. The two-divergent characterization in §5 is a cited theorem of the [exclusion paper](../paper/projection.tex) with its own [formal proof](../verification/DivergentEquality.lean#L51).
- §5 now describes tuple coding and distinguishes deciding root activity, enumerating list judgments and enumerating a difference between two **given list** tests. The last search uses 0′. This does not give an enumeration of arbitrary profile differences in 0′.
- The reader asked for preservation of divergence by context composition. Arbitrary contexts can erase a divergent input. The required fact is [literal composition](../verification/DivergentProjection.lean#L28), now Lemma 5.1. The named-context theorem is applied only to agreement for the observation. Divergence is tested on the indexed outputs.

The final edits are the integrator's responses. The reader did not sign off the final text. No mathematical counterexample emerged. The independent formal review and kernel checks apply to the unchanged proof revision.

## Verification

The [clean replay](../results/mixed.json) checked 1,816 exact axiom lists. Lean and Nanoda checked the same 7,581 declarations. I inspected all ten rendered pages, 55 internal links and 30 external annotations. All 22 distinct addresses resolved, and 21 line references in 13 pinned files were checked. Tectonic reported no missing references, glyphs or box warnings.

A clean clone of [fb8227c](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/fb8227c66d1e24a0913b5298ffb083be91f4f2e2) reproduced the standalone source archive. Using the same Tectonic 0.17.0 and cached resources, the unpacked sources reproduced all 18 PDFs (129 pages) byte for byte. The [manifest](../results/papers.json) includes the exact hashes.
