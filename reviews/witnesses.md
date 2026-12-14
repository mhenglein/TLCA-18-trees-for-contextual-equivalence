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
