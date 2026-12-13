# What can the projected test decide?

13 December 2026 · [Issue 69](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/69) · bases 1edf5ad and fde7f86 · [C031](../research/claims/C031.md) and [C032](../research/claims/C032.md)

Let B denote the second jump. For disagreement F we have F(i) iff K(i) or ∃j U(i,j), where K is c.e. in B, U is a difference of two sets c.e. in B and U ≤ₜ F. The term-specific proof is in [the article](../paper/projection.tex). The following checks delimit what would suffice for a converse.

## Two implications already in Lean

If U ≤ₜ B, then F is itself c.e. in B. Thus any F outside the lower cone of B computes some difference over B outside that cone. This includes F incomparable with B. The difference may have exactly the degree of F. A finite extension construction supplies a degree strictly between B and its jump that fails this condition. These two results refute sufficiency of the earlier outer bounds. They do not imply that all degrees with the new property are realized.

## Why the other case of the split remains

Wrapping a term p as Ω p prevents a weak head answer but changes the test to reachability of X. At X empty, Ω succeeds and I fails. Both Ω Ω and Ω I fail. The simplest replacement thus loses this distinction in the empty context. This example alone does not show that the wrapped terms agree in all contexts.

There is a stronger obstacle to preserving arbitrary argument tests. For X consisting just of I, W(I) holds but no term without a weak head reduct can reduce to I. There is no map sending every term to a divergent term and preserving W for this X. This does not rule out a different encoding on pairs. Nor is it legitimate to use an oracle for B on the sole assumption that F computes 0′.

## A candidate normal form above B

**Follow-up.** [C033](../research/claims/C033.md) now proves the single-witness statement and an equivalent relative 2-REA condition in Lean. It allows repeated birth certificates and keeps the least survivor. The following is the original argument.

This is an ordinary argument about sets. It has not yet been used to establish a realization theorem. Assume B ≤ₜ F. Write U = R minus T with R and T c.e. in B. We can arrange at most one surviving witness per i.

- For input i, create a candidate for j when R(i,j) is enumerated for the first time. Also create an uncancellable candidate if K(i) appears. Give each candidate a unique time code using a fixed computable order on finite stages and their outputs. Whether a particular time is a birth, and its label, are B-decidable. A regular candidate is cancelled exactly if T(i,j) ever appears, even before birth.
- Accept time t if there is a birth then, every earlier birth is cancelled, and the birth at t is never cancelled. The first two conditions together are c.e. in B, the third is co-c.e. in B. This defines a difference V over B. Its unique possible witness is the earliest uncancelled birth. Thus F(i) iff ∃t V(i,t).
- F decides V. Use B to find the finitely many births through t. At any regular birth use U to tell if the candidate survives. This works because R has already occurred at every such birth. The extra candidate always survives. In particular, F finds the unique witness on positive inputs and recognizes absence on the others.

The next test is whether streams of paired closed terms can realize this normal form with no extra oracle cost on arbitrary inputs. A positive answer would still leave parameters whose degree does not compute B. The required full upper reduction must handle unrestricted terms and their finite replacement paths. Reading a selected row alone is insufficient.
