# Review of the finite-row separation

14 December 2026 · [A024](../research/approaches/A024.md) · [proof](../notes/2026-12-14-witnesses.md) · base `e9faef1a8ef2cf42140e92d07c1deede8b4e1219`

## Mathematical reading

A fresh internal AI reader with no construction history read the draft with SHA-256 `fbe307258b51f769cefeff432edb802f328784c5764b922b669b2fc718e30528`. This was an independent ordinary proof review, not external peer review. Two other readers worked on positive and negative approaches and checked the priority design. They were involved in the construction.

The fresh reader found no outstanding mathematical objection. The reading checked the tagged representative, both directions of [realizeProjection](../verification/TLCA18.lean#L446), the [closed outputs](../verification/HitResult.lean#L23), and where [C033](../research/claims/C033.md) needs the second jump. It explicitly tested an empty query word, previously cancelled inputs, permanent waits, discarded tails and simultaneous hypothetical oracles. It checked the separate enlargement by an enumerable disjunct. The review did not cover the new Lean proofs.

## Objections and repairs

* Giving every growth action its base priority could starve all later requirements. A separate rank for each successful child allows infinitely many successes without infinite injury to a fixed rank. A failure with rollback acts at the base, invalidating every intervening computation that might rely on the earlier row.
* An empty growing row could lose its protected negative answer at a later insertion. Reserve the row immediately and add a seed point before releasing it for growth. Retain a global cutoff even after resets. In a search for an isolated fresh witness, allow a whole finite block. This makes a failure stable under ordinary tail additions to the replacement singleton.
* In finite reflection of a triple, copy common endpoint cells into the middle. This preserves the intersection condition because those cells were already in the original middle setting.
* In the extension by K only a finite stage of K is inspected. Check the entire enumerated prefix on entering growth and continue the monitor after a failed child. A wait for entry never uses a decision of nonentry.
* The two-hit example distinguishes a supplied graph from its degree. A bound on one hit and a bound on every hit have different meanings even when the domain computes the graph.

The revised mathematical note `2062e7a9f2ae974fb84641c51fafc878a3ce4da3473434cf228faf87d32208b6` incorporates the clarifications. The proof concerns a numerical refinement. It changes no earlier theorem, lambda semantics, manuscript or claim of authorship.

## Independent formal reading

A second fresh internal reader checked the 18 new Lean modules at local revision `53ce0304eeac4284642afe94cfee25f4f76b209a`, their imports, the adaptive machine definitions, the two earlier theorems and the audit registration. The SHA-256 of the sorted `shasum -a 256 verification/Witness*.lean` listing is `71a0f9cd18ff64a1205e41a881eb9497b3cef6eafad5e552e6988ec2e7f9cbfb` in filename order. The reader checked the actual declarations against the axiom output. The replay below was run separately by the integrator.

* [noFinite](../verification/WitnessGrowth.lean#L190) requires V ≤ₜ F, the complement of its domain enumerable in F and the complement of the test domain enumerable in the proposed domain. [noEquivalent](../verification/WitnessDegree.lean#L112) obtains these from the two reductions and the projection equality. [infinite](../verification/WitnessInfinite.lean#L47) replaces every earlier row by the correct bit with witness zero. The prefix is a finite constant.
* [tableProjection](../verification/WitnessDegree.lean#L98) gives the literal input to [realizeProjection](../verification/TLCA18.lean#L446). The same primitive recursive parameter works in both directions. The closed-pair map has polarity **disagreement**. The quantified upper reduction covers all finite open pairs and named capture. The two components of the difference are enumerable using the second jump. Only the graph must be decidable by the projected set. We make no assumption that this set can run either enumeration.
* The reading traced finite reflection on a common background, the cost of choosing a certificate, both waits, cancellations before birth, resets after a child's failure and the difference between an isolated block and the final row. It checked preservation of uses and abandoned points, stabilization, the change bound and both strict degree bounds. [comparableUnique](../verification/WitnessSpectrum.lean#L34) uses the earlier single-witness construction only on the upper cone. The lower cone uses position zero.
* The revised [firstHit comment](../verification/WitnessInfinite.lean#L84) distinguishes deciding the graph of the least hit from obtaining a total function. The latter uses a domain decision. The example with two witnesses, the criterion using H ⊕ V and the modified construction with an extra K on output are ordinary arguments. None is a premise of the formal result.

The reader found no outstanding objection. All 187 local modules are reached from `WitnessSpectrum` in the checked order. The 357 new explicit declarations have exact axiom registrations. The 1,953 older entries are unchanged. The earlier public declarations and their source line numbers are preserved.

## Clean replay

The [receipt](../results/witnesses.json) records the clean proof revision, source hashes, tool versions and separate verdicts. With Lean 4.36.0, Peng's revision `8f335ecae545302588613fbad64c0ca75cc20dc6`, Python 3.13.13 and one Lean thread, run from a clean proof checkout with a fresh sibling directory.

```sh
LEAN_NUM_THREADS=1 python3 scripts/reproduce.py --formal --output ../TLCA-18-check
```

Infrastructure PASS including 29 tests. Formal PASS including all 2,310 axiom comparisons and the Lean and Nanoda replays of 8,309 exported declarations. Export SHA-256 `f1b18a6606a70ac50a77e5860eec1163ae4043bb2256991175426b43a9ee7193`. The accepted axioms are propositional extensionality, classical choice and quotient soundness. Research experiments NOT_RUN because none is registered. This accounts for the experiment summary `INFRASTRUCTURE_ONLY`. No finite simulation is used as proof.

## Manuscript reading

A third fresh internal reader checked the [new article](../paper/witnesses.tex) against the ordinary proof, public declarations, search and priority definitions, hypothesis boundaries, line references and replay counts. The draft `12cdaa1f50f4730e5e96d28471d187f5d9871b96e03d492e0a1b7c7c5efb7a65` needed two clarifications. The abstract now restricts the parameter to decidable sets of allowed arguments. The bound in Proposition 6.1 is total even at an empty row. The revision also specifies primitive recursive pairing, least valid certificate selection, column zero on the fresh row and the nested enumeration form of the change bound. The reader rechecked source `7c4605a42629026c9aa4c6124284f4d93fe7303ff15bfc9c17ad2dc187be5b9f` and had no remaining objection.

The integrator inspected all nine rendered pages of the [reading copy](../output/pdf/witnesses.pdf), including the quantifiers, transitions between pages, equations and verification table. Tectonic 0.17.0 produced no significant warnings. The twelve distinct external targets are the two issue threads, three earlier declarations at the base, three companion PDFs at the base, Peng's two pins, the problem sheet and the Slaman–Shore paper. The underlying pinned files, line targets, links and internal destinations were checked. The table uses local proof locations for the new declarations because the revision is local. This is the first edition. No existing article was replaced. These readings are internal AI checks. No external review, submission or literature priority is claimed.

## Standalone reproduction

Local article revision `f2ebf71a0a76d30021d0051d8469f6903241a39c` was cloned cleanly. Rebuilding the witness PDF and packaging the sources again gave identical bytes. All 22 existing archive members were unchanged. The only addition was the article source. On the first offline build of the unpacked archive an earlier article needed the uncached Latin Modern metric `rm-lmr17`. The standard build fetched the missing resource. A fresh extraction then also passed offline with `python3.12 paper/build_tex.py --cached`.

Both standalone runs matched all 20 PDFs byte for byte, including the 19 unchanged reading copies. The [build record](../results/papers.json) covers 153 pages. All 632 internal annotations resolve. The new article has 51 internal and 12 external annotations. The proof, publication artifacts and review are local to the named branch. Public default-branch checks for this new edition remain outside this handoff.
