# Scope and verification plan

13 December 2026, Codex, base da98e995e333c68cdf31cbad3da52c23db531ef1.

- A001. Check for an existing solution before pursuing finite-state folds. Stop if found.
- A002. Compare Peng Theorem 1.1 with each row of the original. First unpack weak head success using ordinary beta steps. Repeat for top, strong, relative strong and head activity. Check named capture, repeated uses and finite separation. A single hidden closedness or stability assumption would fail the comparison.
- C001. Import the pinned upstream proof. Check both implications on all finite inputs. Test capture, open terms, nonconstant probes, and a redex-sensitive X. Reject any disagreement, unexpected axiom or failed kernel replay.
- C002. Inspect the coinductive extension against the cited strong convergence convention. Separate the Lean bridge from the external theorems. Do not infer a theorem about infinite inputs.
- Compare independent paper reconstruction and source review. Record dissent. Reproduce from clean Git, verify linked sources and remote checks. No new research unless a specific gap survives.

This is a proof audit. No search bound or decision procedure applies.

## Follow-up requested after the audit

[A003](approaches/A003.md) studies fixed target sets and their limits as a separate question. The original verification and problem statement stay unchanged. Test the criteria in C003–C006 by formal proofs, two strictness examples and a uniform lower bound.

## Exact classification requested after the fixed examples

[A004](approaches/A004.md) asks when one parameter gives exactly beta conversion for all finite terms. C007 tests return and disjoint replacements inside X. C008 tests their independence and a structural consequence. Keep the approved five-observation question unchanged.

## Five follow-up investigations

[A005](approaches/A005.md) records the order and acceptance tests for finite-state recognition, exact index complexity, single-site edits, effective representation of other theories and Lean proof simplification. Preserve the classification and separate each boundary result from its open extensions.

The results are [C010](claims/C010.md), [C011](claims/C011.md), [C012](claims/C012.md), [C013](claims/C013.md) and [C014](claims/C014.md). The [replay log](../results/README.md) lists the exact proof boundaries and clean checks. See the individual claims for the program interpretation of the effective results.

Two further Lean checks strengthen this verification. [C015](claims/C015.md) proves that the term used in C011 and C012 exists. [C016](claims/C016.md) supplies closed program witnesses in the two translations of C013.

## Numerical program indices

[A006](approaches/A006.md) closes the gap between the logical reduction and a numerical hierarchy theorem. First reduce separation to [one application](claims/C017.md). Verify PR coding, a finite certificate checker, specialization and single search. Derive [Π₃-completeness](claims/C018.md) and [Π₂-completeness](claims/C019.md) for concrete indices. Prove equivalence to classical partial recursion for both matrices and reductions. Check both outcomes, partiality and capture, then compare independent readings with the [combined proof replay](../results/indices.json).
