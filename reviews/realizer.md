# Review of the diagonal search representative

13 December 2026. Issues 20 and 21, proof inputs [ccc3fa4](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/ccc3fa46b018024f8377a0791d09834d46e65d97). [C015](../research/claims/C015.md) discharges the representation hypothesis in the earlier formal statements of C011 and C012.

## Paper reconstruction and objections

The first reader started with Problem 18, then read the paper before any Lean files. They reconstructed the loop and accepted the liveness argument, conditional on the finite stage function having a program. They judged the first account of that program a sketch. They requested explicit representation rules, the lambda and application clauses of the one-step enumeration, the coding, exact stage bounds and a statement of the verification command.

We revised the [paper](../output/pdf/realizer.pdf) to four pages. The equality and constantly false tests are examples using different programs. The main test uses one fixed F. Page 1 specifies the input numeral, each counter and the result of each round. Page 2 quantifies the representations and gives the closure rules. Page 3 gives open syntax, lifting under binders, substitution at zero and all step cases. Page 4 gives the actual codes, old-stage-only premises, verification revision and command.

Three details in the objection need care.

- Factorization gives a path to an abstraction whose body can still reduce to the desired body. Requiring exactly the same abstraction would be too strong. Only the outer constructor is needed.
- The Boolean must select the correct branch. We do not require normalization of the test to a particular syntax for true or false.
- Generated conclusions need not stay in the syntax pool. Finiteness follows from processing the previous finite lists once. No unpairing procedure or closure to a fixed point occurs. The forward test of code equality rejects malformed codes.

## A further reading of the revised paper

A fresh reader of Problem 18 and the two addenda found the revised proof sufficient to reconstruct the closed term. They wanted the substitution for a redex distinguished from general substitution and more explicit bounds on the finite pools. We clarified instantiation on page 3 and gave the two pool lengths and the bound on conclusions on page 4.

We checked those counts against [the definitions](../verification/Diagonal.lean#L15). For u terms and v lists the next lengths are 1+2u+u² and v(1+u²). With c old conclusions, retaining, reversing and wrapping them uses 3c entries. Composition and application use at most 2c². Add u reflexive pairs, the r immediate edges, at most v generators and at most u² pairs by explosion. These are mathematical counts of list entries with repeats. No time bound or additional Lean theorem is claimed.

## Separate source and declaration review

The source reviewer compared Problem 18 and both uses of the representation premise with the five new modules. They checked that [searchTerm](../verification/UnboundedSearch.lean#L140) proves the exact [Represents](../verification/Coding.lean#L99) hypothesis consumed by [reductionFor](../verification/Coding.lean#L102) and [Hierarchy.effective](../verification/Hierarchy.lean#L240). The same closed witness works for every input. Equality of syntax codes is literal, even on open terms.

The reviewer accepted both the positive reduction to Church zero and the negative argument using head determinism and factorization. The latter rules out reaching any abstraction. The formal proof does not need a general theorem about absence of normal forms. Its only numerical search is the one specified in C011.

## Reproduction

All 491 axiom sets matched, with no addition to the three allowed Lean axioms. The [clean receipt](../results/realizer.json) reports 29 infrastructure tests and 4,882 declarations accepted by both kernels. The linked statements, the four rendered pages and the 39 PDF links were checked. The proof constructs an existential witness. It does not print or time an expanded lambda expression. The [later review](indices.md) covers the numerical hierarchy and program indices.
