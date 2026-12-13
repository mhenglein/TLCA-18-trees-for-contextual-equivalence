# Classification above 0″

13 December 2026 · [Issue 80](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/80) · [C034](../research/claims/C034.md) · [Proof pin](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/0cbe141ca01f3207a39e2e40e65f0a167b8e7f79) · [Article](../paper/cone.tex) · [Evidence](../results/cone.json)

Two internal AI readers worked independently. Neither ran a build or made edits. These readings are separate from the kernel checks and from external peer review.

## Reader starting with the problem and paper

The reader used the [original sheet](https://tlca.di.unito.it/opltlca/problem18.pdf) and the manuscript alone, before any Lean or prior project records. They reconstructed the two enumerations, first survivor, cells and tapes, frames, simulation, finite refinement and final parity decision. They identified the imported projection theorem, Peng's list criterion and the earlier stack construction.

The first verdict was to withhold publication. The reader proposed the matrix f(j,k,l) iff k = l = 0. Each row emits one pulse, with possible drops at arbitrarily late times. Could the residual after removing a finite suffix keep returning to a root redex? The draft gave too little detail on this point.

The pulse test is a genuine negative input. For any proposed successful list of length m, eventually every depth is at least m+1. Removing m+1 arguments preserves a nonempty transition at every stage. The remaining operator cannot expose a lambda. Removing just m therefore leaves a top form with an extra permanent argument. Later pops cannot consume it. No redex inside the operator is at the root of this application. The same list must still work at the chosen later stage, contradicting its length. This uses [preservation of that list](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Observation.lean#L195-L210), [the length bound](../verification/ActiveStack.lean#L32), [residual steps](../verification/ActiveStack.lean#L54) and [both directions of activity](../verification/ActiveStack.lean#L97). Section 3 now gives the residual calculation, the fixed list argument and this example.

Other changes in response to the reading follow.

- Distinguish the two relatively enumerable arrays from their difference. The latter need only be decidable from F.
- State the [full beta factorization](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Core.lean#L91-L106) used before weak head determinism. Give the simultaneous substitution and literal capture rules. Include the case of a zero clock in the common reduct argument.
- Spell out the parallel step for cell replacement, including copying, erasure and steps under a binder. Keep the separate stabilization time for each context. The suggestion to give invalid context codes parity zero is unnecessary. [Every code decodes](../verification/TopCodes.lean#L8) and [coverage is surjective](../verification/TopCodes.lean#L102).
- Delimit the conventional coding of oracle machines. The finite lambda calculus and its reductions, context filling, activity, exposure and comparison are part of the formal proof. Add links to the supporting declarations.

On a second paper-only reading, the reader explicitly withdrew the pulse objection and accepted the list argument, arbitrary reduction, capture, scope and cost changes. They requested more detail on the first clock contraction, context data and term-level iteration. I added the transition with the time numeral, the recursive decoder from [term](../verification/TermCodes.lean#L9) and [list](../verification/ListCodes.lean#L7) codes, and the explicit comparison of the body of the one-binder clock with that of a tape. The reader did not inspect Lean. That was a separate task.

## Independent formal reading

The formal reader found no blocking defect. They checked the representative, complement and both adaptive directions of [the statements](../verification/TLCA18.lean#L320). Necessity chooses disagreement. The converse starts with an arbitrary representative satisfying the two relative enumerations. The many-one target is disagreement. The closed pair is visible in the witness. The degree equivalence is for all pairs.

The reader traced the primitive recursive supply, full beta and clock preservation, captured variables in both simulation and syntactic frames, unrestricted path extraction, finite refinement, and the per-context eventual parity test. They checked prefix bounds, position zero and nonunique surviving candidates. They found no hidden oracle in X or additional axiom. Their editorial requests were to retain Peng's credit, distinguish degree and representative, cite the projection result and keep the 0″ hypothesis explicit. Those distinctions occur in the abstract, first theorem and discussion of dependencies.

## Construction and checks

The [data task](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/77) supplied the paired bank. An initial [simulation attempt](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/78) aligned weak head steps. That argument lacked closure under arbitrary beta reductions, including steps inside the recursive copies. It was left separate. The integrated [tape inversion](../verification/SeriesMirror.lean#L24) works on an arbitrary reduction to an abstraction. No weak head restriction is assumed. The controls in [SeriesControls](../verification/SeriesControls.lean) show agreement, disagreement, a later agreeing tail, a mismatch at zero and both endpoints.

The clean replay matched 311 Git files, including 139 unchanged formal inputs. It ran 29 tests, checked all 1,647 axiom sets and verified 7,325 declarations in Lean 4.36.0 and Nanoda. The article compiled with Tectonic 0.17.0 without missing glyphs, reference or box warnings. I inspected the eleven rendered pages, including the declaration table and references. All 68 internal destinations resolved. The 40 external annotations yielded 26 addresses with HTTP 200 or 206. All 32 GitHub fragments were checked against 18 pinned files. [Paper hashes](../results/papers.json) and [public readback](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/76) cover the release.

From a fresh clone at [0c0313f](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/0c0313fadcab0477d788cecb72c93861532d88df), the standalone archive reproduced all sixteen articles, 109 pages, byte for byte. From another fresh clone at [07e2d70](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/07e2d70d95f74b57cca7dbc3b7c9313506e80c6a), the final article with the additional details reproduced identically. All fifteen other articles matched the previous clean build. The final ZIP matched its regenerated copy. The proof and checker inputs match the full replay. No unresolved objection remains from the two internal readings. [Q003](../research/questions/Q003.md) is open outside this cone.
