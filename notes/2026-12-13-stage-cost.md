# Stage information when the target does not compute 0″

13 December 2026 · [Question 79](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/79) · [Q003](../research/questions/Q003.md) · [C033](../research/claims/C033.md)

An independent internal mathematical reading found the following obstruction to using a given presentation verbatim. This is a paper argument about the choice of finite stages, separate from the formal equivalences.

Write B for 0″. In the projection condition, F(i) means K(i) or the existence of j in a row of U = A minus T. K, A and T are c.e. in B, and F computes U. For a proposed stage s and label j the death test in C033 has complement

    K_s(i) or (A_s(i,j) and U(i,j)).

If F computes these two stage tests, the rest of the first-survivor proof needs no access to B as a decision oracle. This holds in particular for B ≤ₜ F. The final sets alone need not provide the stage information.

## Counterexample to uniform use of the supplied stages

Use the halting degree with a padded representative F whose even members are all present and whose odd members encode 0′. Put K and T empty, and A(i,j) iff j = 0 and F(i). Then U = A ≤ₜ F. Present A by a B-computable increasing family of finite sets. Insert (2n,0) at stage 2n for n in B, and at stage 2n+1 otherwise. On odd inputs dovetail the ordinary enumeration of 0′. The indexing here counts rounds of an oracle enumeration. Equivalently specify the stage test by the displayed bound on each input and a single query to B.

Since K and T are empty, the death bit at input 2n, label 0 and stage 2n is false exactly when n belongs to B. F cannot decide this test, by strictness of the jump. This is a failure of that presentation. It does not show that every presentation fails. In fact A itself is already a single-witness graph for F.

## Remaining question

Can every degree with some representative satisfying [C031](../research/claims/C031.md) also be represented as the domain of a difference over B with at most one witness in each row, with graph decidable by its domain? If so, the domain and the finitely many earlier graph queries decide each tail. A set already equal to a difference over B needs just position zero. The example above leaves the general question open, including degrees incomparable with B. The comparison algorithm in [A020](../research/approaches/A020.md) also uses B for its last query. Removing the stage dependence alone would leave that cost.
