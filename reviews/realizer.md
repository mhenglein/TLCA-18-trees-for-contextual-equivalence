# Review of the diagonal search representative

13 December 2026. Issues 20 and 21, proof inputs [ccc3fa4](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/ccc3fa46b018024f8377a0791d09834d46e65d97). [C015](../research/claims/C015.md) discharges the representation hypothesis in the earlier formal statements of C011 and C012.

## Paper reconstruction and objections

The first reader started with Problem 18, then read the paper before any Lean files. They reconstructed the loop and accepted the liveness argument, conditional on the finite stage function having a program. They judged the first account of that program a sketch. They requested explicit representation rules, the lambda and application clauses of the one-step enumeration, the coding, exact stage bounds and a statement of the verification command.

We revised the [paper](../output/pdf/realizer.pdf) to four pages. The equality and constantly false tests are examples using different programs. The main test uses one fixed F. Page 1 specifies the input numeral, each counter and the result of each round. Page 2 quantifies the representations and gives the closure rules. Page 3 gives open syntax, lifting under binders, substitution at zero and all step cases. Page 4 gives the actual codes, old-stage-only premises, verification revision and command.

Three details in the objection need care.

- Factorization gives a path to an abstraction whose body can still reduce to the desired body. Requiring exactly the same abstraction would be too strong. Only the outer constructor is needed.
- The Boolean must select the correct branch. We do not require normalization of the test to a particular syntax for true or false.
- Generated conclusions need not stay in the syntax pool. Finiteness follows from processing the previous finite lists once. No unpairing procedure or closure to a fixed point occurs. The forward test of code equality rejects malformed codes.

## Reproduction

All 491 axiom sets matched, with no addition to the three allowed Lean axioms. The [clean receipt](../results/realizer.json) reports 29 infrastructure tests and 4,882 declarations accepted by both kernels. The linked statements, the four rendered pages and the 39 PDF links were checked. The proof constructs an existential witness. It does not print or time an expanded lambda expression. The ordinary numerical hierarchy and program-index arguments remain separate.
