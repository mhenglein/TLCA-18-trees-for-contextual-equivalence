# Review of replacement cost

**Later verification.** [C015](../research/claims/C015.md) now proves the premise used for the unbounded example in Lean. The review below describes the earlier revision.

13 December 2026. Issues 17 and 20. The new proof files at [12a82d5](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/12a82d5c82b1f0351e38d2c89c02a40480c4060b) are unchanged in the [combined replay](../results/sites.json) at bfef0a0.

## Source and formal definitions

An independent read-only reviewer checked the original question, C007, C012 and all three proof modules. They found no mathematical or formal mismatch. They verified that Cuts uses arbitrary reducts, interpolation is on R(X), and the k+1 and k bounds in [strict](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/blob/bfef0a06833e5b19393496775071e22795f0f06b/verification/Branches.lean#L252) have opposite signs. Dry excludes unintended successes after unrestricted reductions. The guard cannot cross a constructor. The unbounded test treats both orientations and uses the explicit conditional premise of [effective](../verification/Hierarchy.lean#L240).

The reviewer saw local module checks, with integration and the receipt still missing at the reviewed proof commit. The combined source check now records 337 exact axiom reports and 4,539 declarations accepted by Lean and Nanoda, with 29 infrastructure tests passed. The classical lambda-definability step in [C011](../research/claims/C011.md) is still external. Only the single unbounded example uses it.

## Independent reconstruction

Another reader reconstructed the paper after the original problem, before Lean. The first version's use of A,B in both directions on page 3 obscured the difference between an arbitrary pair being separated and a special pair escaping the proposed bound. The upper bound uses arbitrary P,Q. The lower bound takes G = Ω A and H = Ω B. The reader confirmed the distinction upon rereading. We made the guarded reducts, cost before restoration, binding and arbitrary orientation explicit. The proof of the auxiliary tests is invoked as an earlier theorem and linked.

An exploratory suggestion using a Boolean selector fails to provide the needed global argument. In particular, just checking the two original sites misses sites created by reducing the surrounding code. We instead count disjoint good leaves in every literal member and prove invariants under every parallel step. These results concern the cost in C007, with no change to the original one-hole question or its attribution.
