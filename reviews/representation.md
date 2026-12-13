# Review of representation by decidable parameters

**Later verification.** [C016](../research/claims/C016.md) now gives an additional Lean equivalence with witnesses in a specific model of closed programs. The review below describes the earlier revision.

13 December 2026. Issues 18 and 20. [C013](../research/claims/C013.md) is a follow-up concerning the fourth observation. Peng's first-visit trees already answer the original five-part question. This paper does not propose another solution to it.

## Independent reconstruction from the paper

A fresh reader read the original problem and then reconstructed the argument without opening Lean. They saw the two obstructions and the algebraic and effective parts of the characterization. They found the context induction and the two program inputs too compressed. They also wanted to know which predicate the twin example denotes. The [revised paper](../output/pdf/representation.pdf) spells out the role of X and Y, the capture calculation, all context cases, enumeration by stage, the coding and validity of finite lists and the two finite searches.

The reader questioned whether the growing term argument assumes arbitrary beta reduction preserves its exact list of arguments. That would be too strong. [Floor.push](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Observation.lean#L159-L161) takes the one weak head step from T to T I and the hypothetical list of T itself. This directly gives a second list for T. [Uniqueness](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Observation.lean#L212) rules it out. Page 1 now states the rule and instantiation explicitly. The reader accepted the revised argument on a second reading. They asked for precise scope, references, the binder equality, and the justification for the positive example. We added all four, including direct links to the weak step and the twin theorem.

## Separate source and declaration review

A second reviewer compared the original statement, the revised paper, the formal proof and the tree definitions. They checked capture and shadowing, the floor predicate including empty lists, the negative examples, the rank argument and the finite graph condition. They found no substantive mismatch. The Lean statements rule out any theory containing the indicated equations. Applying these to the named trees uses their published bottom clauses.

The reviewer stressed an important limit. Lean checks transformations between Boolean functions and their specifications. The existence of **computable** witnesses in each direction uses the ordinary proof that these finite operations on codes yield total algorithms when supplied total algorithms. No assumption equates all mathematical functions into Bool with programs.

## Evidence

[Proof inputs at d49080c](../results/representation.json) passed all 384 axiom checks and both independent kernel checks of 4,685 declarations. The three added modules match [dc132e1](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/dc132e1190ee608ce5e6642739c9b4b0286efa4a). The four pages were rendered and inspected. All 34 PDF links have HTTPS targets. Lean links and proof file hashes were checked against the pinned sources. No priority claim.
