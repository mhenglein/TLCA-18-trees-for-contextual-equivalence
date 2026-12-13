# Historical Lean and journal drafts

13 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/84) · [Comparison revision](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/tree/012c0a5f38f3a8c836d346f6a4d505c56c1599cb) · [Independent journal reviews](journal.md)

**Decision.** [C033](../research/claims/C033.md) concerns the normalization of a numerical projection above the second jump. It replaced none of these three attempts. C022 covers the three observation tests. C027 uses a different priority construction. C034 solves the tape comparison for which the third attempt was written. One distinct auxiliary result about delayed comparisons is worth retaining for review. It is outside the published proof. The nine earlier paper edits contain no additional theorem requiring integration.

## Formal inventory

All five checkouts retain their original files and branch heads. No branch or draft was imported. I checked the first two files as separate modules from local commits. The third file was untracked. I used private copies with the pinned Lean 4.36.0 and previously built imports, one process at a time, with `lean -j1 -DwarningAsError=true` and appended `#print axioms` checks. These are local elaboration checks. They are separate from the released exact-axiom audits and kernel replays.

1. **`codex/TLCA-18-active-upper` at `40a4ed66618006bff9116c50640d46366cea334a`**. The only added module is `ActiveQuery.lean`. Lines 53 and 454–462 give a primitive recursive matrix with quantifiers ∃j ∀k ∃l for each single-term test. The tests are unrestricted strong activity, the parameter consisting of the identity alone, and head activity. All three declarations `TLCA18.Ber.strongQuery`, `idQuery` and `headQuery` passed. Each reports propext, Classical.choice and Quot.sound. [C022](../research/claims/C022.md) passes these same existential witnesses directly to [context₄](../verification/ActiveBound.lean#L79) in [enumerableUpper and headUpper](../verification/EnumerableActivity.lean#L121), using [activity_iff](../verification/EnumerableActivity.lean#L97). The first two parameters have trivial enumerations. The draft has different list code and convenient names. The proof content is present on main.
2. **`codex/TLCA-18-priority` at `110753a93f1e835fda5c6560918c4991e84d4a68`**. The only added module is `Injury.lean`. It encodes two finite sets, witnesses and restraints explicitly. The last theorem [line 305] is `TLCA18.Oracle.canActP`, primitive recursiveness of a local action test. It passed with propext, Classical.choice and Quot.sound. It gives neither the effectiveness of an entire run nor a limiting diagonal theorem. Its representation-specific lemmas remain on this branch. As recorded in [A013](../research/approaches/A013.md), [C027](../research/claims/C027.md) instead uses an action history, proves [stepP, runP, simulate and enumerable](../verification/HistoryStage.lean#L97), then [diagonal and injury](../verification/HistoryDiagonal.lean#L15). No released proof needs the earlier representation.
3. **`codex/TLCA-18-stream-sync` based on `6f5080795babc2ada959cc9b2db27581b159072f`**. The local `SeriesSync.lean` uses an abstract frame law for a beta congruence R, a predicate X containing the identity with frames testing R, and a relation allowing weak head delays. In `TLCA18.Series`, `Sync.rel` and `Sync.spine` passed with propext alone, and `Sync.steps` with propext and Quot.sound. In particular line 309 pairs a variable spine with a term q. It gives a full reduct of the spine and a weak head reduct of q with the same head variable, equal resulting argument counts and pairwise synchronized arguments. This delayed statement differs from the specialized relation on main.

### Clock failure and private repair

**FAIL as found.** The original `Sync.clock` at line 334 asserts that under stability of O, synchronization of clock k with q implies q reduces to some clock j. It allows j different from k. The normal application constructor at line 359 lacks a premise. Lines 360 and 361 apply a nullary reflexivity proof to an extra argument. The failed elaboration reports `sorryAx` on the clock declaration. No theorem is credited from that failure.

**PASS in a separate copy.** Replace just lines 359–361 in the private check with

```lean
          .lam (.lam (.app (.var _) (.var _) (.var _)))
        have a := h.normal g s nb .refl
        have b := k.normal g s nb .refl
```

Then the clock check reports exactly propext and Quot.sound. The private file including the four audit commands for `rel`, `steps`, `spine`, `clock` in that order has SHA-256 `854448b3c8db85b2ce0d8b14f21e9306f9cb4c22d3ddb1bb157a48ae4e69a716`. The original has the digest below.

This check preserves a possible alternative lemma for independent review. The draft lacks arbitrary beta simulation and a proof transferring every accepted frame through that simulation. [C034](../research/claims/C034.md) uses [Mirror.red](../verification/SeriesMirror.lean#L158), [exact clock equality and frame transfer](../verification/SeriesMirrorTest.lean#L58), and [tapeEq](../verification/SeriesMirrorActive.lean#L54). Exact clock equality there relies on a different relation. No implication for the delayed relation is being assumed.

## Manuscript inventory

The worktrees `TLCA-18-journal-programs` (first five entries) and `TLCA-18-journal-tests` (last four) both start at `1edf5ad18ab4b1d1e0a1c27e06486db28bee8d4b`. I compared each modified source with the journal edition on main, including changed prose, proof blocks, references and link destinations. The [journal record](journal.md) gives the earlier readers' findings.

| Manuscript on main | Disposition of the earlier text |
| --- | --- |
| [Boundaries](../paper/boundaries.tex) | Retains both clock and matching bounds, the external representation argument and the later proof for the particular search. |
| [Effective programs](../paper/effective.tex) | Displays the permanent-list rules and corrects the maximality quantifier. Two draft links used Peng's commit in the wrong repository. Their intended records are [C013](../research/claims/C013.md) and [C016](../research/claims/C016.md). |
| [Indices](../paper/indices.tex) | Retains the two numberings, finite prefix argument, diagonal witness and both hardness levels. Separates acceptance and totality conventions. |
| [Realizer](../paper/realizer.tex) | Gives the explicit closed search and weak head argument, discharging the earlier conditional input for this instance. |
| [Unification](../paper/unification.tex) | Incorporates admissibility in the two stable sets of closed terms. Keeps both the size and persistent-subterm results. |
| [Classification](../paper/classification.tex) | Explicitly transfers both recovery tests, preserving the trace argument, capture and boundary cases. |
| [Representation](../paper/representation.tex) | Distinguishes the finite-graph obstruction for a specified set from the existence of a different set giving the same theory. Keeps the positive pair example. |
| [Sites](../paper/sites.tex) | Distinguishes one edit in the closure from the strict thresholds in literal members. Keeps disjoint sites below binders and independently chosen reducts. |
| [Two tests](../paper/two-tests.tex) | Preserves both tests, the normal example and the size obstruction. As in the classification paper, Scott's 1984 private communication is credited through Honsell and Ronchi Della Rocca, Theorem 8 and reference 11. |

The two changed claim links above were the only missing target paths after normalizing revisions, URI escapes and line fragments. Stale pins and unsupported draft bibliography entries are excluded. The public bylines, citations and article files are unchanged by this check.

## SHA-256 of the original inputs

```text
3676c9a104bcc3e305866abcb58f9477b7e07b693e9f58b20dd70c58f46e4b67  ActiveQuery.lean
4c3e0be74eca3083ec440ca7ef79516857bc90df2d9dfd3dffdda91660cbeb38  Injury.lean
6304a33a6e3930a96a69b352aedcb7d7791f662cf5746566218bb5770612ec42  SeriesSync.lean
5948161315e1696d47487e4c0945976172beaa4d9344ac07a4ec9ea14d401908  boundaries.tex
8ca775d5c26d71f986d85669edb1ef66b9b977b6c4e73e1ecee600c0aa75f20a  effective.tex
7d1805f6c9a1bee9f62b6fd646d8c47ea1e625305870b70c8e09eaa3b2c60a49  indices.tex
88efdde6b8259ad9a4a4c8a30f8b6387ce868a7fbd1e085fa57fd0e3701991fb  realizer.tex
917745430228f5da21e63c6d07bc1a6a174967fd7ea012c75b97afbf16d4b347  unification.tex
f309f692a66636e7ac8a38e199ec46d8c5f1a19a6351567bf24b7186606f5252  classification.tex
24b040b482e961bfbcc86637367e4fe3f942c51261f265964709d533857d488a  representation.tex
eab061c26e123d122f251af377204828b0c5829af4c11d97d72d4eb40b9bf047  sites.tex
ebcabcc9bdcaddf87b7471cfbaa968ed7cc36d4422a5186acf52e91db65a8fcb  two-tests.tex
```
