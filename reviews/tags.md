# The lower cone and difference representatives

13 December 2026 · [Issue 83](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/83) · [Claim](../research/claims/C035.md) · [Proof revision](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/10434232b1dd799a89e9cc441d4edebbd6e1edfe) · [Article](../paper/tags.tex) · [Replay](../results/tags.json)

Two independent internal AI readers checked the manuscript and the Lean statements separately. Neither edited files or ran a build. These readings and the kernel checks have different purposes. There has been no external peer review.

## Reading the manuscript from the original sheet

The first reader reconstructed the final decision procedure, including the order of the ordinary halting tests and the finite queries to F. They initially withheld approval over the meaning of a marker. If arbitrary nested occurrences counted, the proof using top forms would fail. They offered Ω (Ω N₁) and a step creating a numeral below a binder.

The article now defines the marker by the shape of the whole term at a fixed distance down the left spine. This matches [Marker](../verification/TaggedSpine.lean#L8). Ω (Ω N₁) is clean and is itself a top form. The reader withdrew their initial claim of root activity and accepted that the nested argument does not count. A second example shows why testing only the initial syntax still fails. The two depth cases now treat shallow and deep markers separately.

Further points raised in the first two readings led to the following checks.

- The driver, its initial term and the time schedule now appear explicitly. For a fixed candidate, every witnessed requirement leads to another advance. A default depth has just one possible time. The article spells out the recurrence and common reduct arguments. It relies on the closed Church programs and the [stack calculation](../verification/ActiveMachine.lean#L25) in the earlier work.
- The manuscript states the convention for finite reduction, gives the source of the capture convention and distinguishes [the coinductive bridge](../research/claims/C002.md) from its external transfinite interpretation. The clock context has no binders and can use any variable names. The [formal instance](../verification/TaggedFrame.lean#L116) uses the same name twice. Membership is always tested on the resulting whole argument. There is no assumed substitution closure.
- Matching parallel reductions handles duplication, erasure and binders before the induction on list length. At length zero a [last-rule argument](../verification/TaggedExposure.lean#L57) forces the cell case on the entire related pair. Both exposure lists are empty. At a positive length each unmatched outer application is structural and transfers its argument into reachability of X. The manuscript makes both steps explicit.
- The expanded exposure needs an arbitrary body path. One may ask for finite evidence of that path without deciding its semantic invariant. The group can travel along a path even if its side changes. The path for the input pair bounds the group in the final search, with no bound required on labels used in auxiliary body paths.

On a third reading the reader withdrew all substantive objections. They identified five points of exposition. I verified the refinements against the [driver](../verification/ActiveMachine.lean#L64), the [positive list case](../verification/TaggedExposure.lean#L78), [marker transfer](../verification/TaggedStable.lean) and [minimalOutside](../verification/TLCA18.lean#L410). The article now identifies both initial head steps, the exact stack lemmas, the frame header environment, the argument removal rule, the operator case of marker transfer and the degree of the difference in the minimal case.

## Formal audit

The other reader inspected the eleven Tagged modules, [the public statements](../verification/TLCA18.lean#L356) and their dependencies. They found no proof-level counterexample. They checked the positive and negative searches in the upper reduction, group preservation and the precise direction of the many-one reduction. The target is disagreement. The reverse comparison is adaptive. The proof supplies a primitive recursive parameter for each permitted difference. It assumes the degree of the first jump as a lower bound on F. It makes no comparability assumption for that realization.

The [examples](../verification/TaggedControls.lean#L8) include both alternatives giving equality and the one giving inequality. The last two public statements concern an escaping subdegree and a conditional minimality result. They imply no existence of a minimal such degree. The reader emphasized the finite hypothesis and Peng's credit. The degree theorem uses his finite calculus, especially weak head and list facts. It does not assert a new tree representation. The upstream theorem on all five trees is separately rechecked in this project.

## Verification by the integrator

[Clean replay](../results/tags.json) at the proof revision matched 329 Git archive hashes. It checked 1,774 exact axiom lists, including 127 new ones. Lean 4.36.0 and Nanoda each accepted 7,517 declarations. The 150 retained source hashes include the proof files, toolchain pin and checker. All 29 repository tests passed.

The ten-page PDF was rendered and visually inspected. It has 78 internal links and 38 external annotations. All 23 distinct external locations responded successfully. The 29 pinned Lean fragments in 14 files were checked. Tectonic reported no missing glyphs, unresolved citations or overfull boxes.

A clean clone of [bfbb147](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/bfbb1475a18b9d91e8f04c60f69d0f7f2b7f4923) reproduced the standalone source archive. Using the same Tectonic 0.17.0 and cached resources, the unpacked sources reproduced all 17 PDFs (119 pages) byte for byte. The [manifest](../results/papers.json) includes the exact hashes.
