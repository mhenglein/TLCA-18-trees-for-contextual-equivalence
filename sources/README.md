# Primary sources

Checked 13 December 2026. Page references use PDF pages. Files remain with their authors.

- [Original TLCA 18](https://tlca.di.unito.it/opltlca/problem18.pdf), updated 4 February 2014, pp. 1–2. [Anthology](https://tlca.di.unito.it/opltlca/opltlcase2.html) dated 21 July 2014. The historical status is insufficient to infer a current open problem.
- Xuyang Peng, [First-Visit Trees for Contextual Equivalence in the Lambda Calculus](https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf), paper commit cc18822 on 12 December 2026. Theorem 1.1 p. 1, conventions pp. 2–5, first visits pp. 5–10, Lean map p. 15. [Lean sources](https://github.com/Galuisss/first-visit-trees-lean/tree/8f335ecae545302588613fbad64c0ca75cc20dc6) at 8f335ec, also 12 December. [Author CI](https://github.com/Galuisss/first-visit-trees-lean/actions/runs/48968373873). No publication priority or official list update inferred.
- P. Severi and F.-J. de Vries, [Order Structures on Böhm-like Models](https://www.cs.le.ac.uk/people/fdv1/fdv1/Distribution/csl05.pdf), 2005, §2 pp. 3–4 explicitly permits capture on plugging. Definitions 5–7 pp. 5–6 give the forms and sets. Definition 7(3) admits arbitrary X and strong convergence. Theorem 18 p. 8 imposes conditions on X for a separate result about meaningless sets. Those conditions do not restrict the question.
- R. Kennaway, P. Severi, R. Sleep and F.-J. de Vries, [Infinitary Rewriting](https://www.cs.le.ac.uk/people/fdv1/fdv1/Distribution/kssv2005.pdf), 2005, Definitions 33, 36, 39, 46 and Lemma 38 pp. 15–18. Compare the explicit finite reductions for W and T and root activity as absence of top normalization. This also gives the criterion attributed to Berarducci (1996) on the sheet.
- Ł. Czajka, [A new coinductive confluence proof for infinitary lambda calculus](https://lmcs.episciences.org/6194/pdf), 2020, pp. 12–13, 19, 23 and 25. See [the external dependencies](../research/claims/C002.md).

## SHA-256 of inspected PDFs

| Source | Digest |
| --- | --- |
| TLCA | `21d938000b4f4b59e5d20a7bc11499e25fa91c9a44d2299a278d63bb6a9bb369` |
| Peng | `6576b1fa7dfdbf3423e2c684cc800aa05e62acd274450cbb21351cfe616c03f7` |
| Severi and de Vries | `5f97d920e268a00aa4f26534b3fa3f85697123607ddfa25cec7257858e0773d6` |
| Kennaway et al. | `a2c7324046a710a267ee8813ee700b564f083e3064df03c1bee6df8de270d2d8` |
| Czajka | `faff68676beec30c13ef81a9034d2d557011a71db865b56dbd7bc814ee80e294` |

## Why the earlier characterizations differ

- B. Intrigila, G. Manzonetto and A. Polonsky, [Degrees of extensionality](https://lmcs.episciences.org/5133/pdf), 2019, Theorems 2.5 and 2.10. For beta-normalization, Hyland’s criterion permits countably many finite eta expansions toward a common tree. For head normalization, the Hyland–Wadsworth criterion permits even infinite expansions. Neither is weak head observation. For example Ω and λx.Ω both lack head normal form, but the abstraction already passes W.
- M. Dezani-Ciancaglini and E. Giovannetti, [From Böhm’s Theorem to Observational Equivalences](https://doi.org/10.1016/S1571-0661%2804%2900167-7), 2001, §3, especially the [discussion on p. 22 of the manuscript](https://www.researchgate.net/publication/220367809_From_Bohm%27s_Theorem_to_Observational_Equivalences_an_Informal_Account) and Theorem 3.18. Literal Lévy–Longo equality distinguishes more than pure weak head observation. Literal Berarducci equality sees arguments under a permanent application, unlike pure top observation. The selectors used for the latter tree characterization extend the language. Peng Example 4.4 gives the concrete Ω I and Ω K control, checked by [same_four and different_fifth](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Examples.lean).
- S. Abramsky, [The lazy lambda calculus](https://www.cs.ox.ac.uk/people/samson.abramsky/lazy.pdf), 1990, Definitions 2.3–2.4 and Proposition 2.5. The applicative treatment starts with closed terms and extends by closing substitutions. The verification here directly uses [named contexts](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Capture.lean#L174-L199).

Discovery used the TLCA title, observation names and author searches, including arXiv, Hexagon and GitHub. A direct lead supplied the recent Peng commits, which the initial searches missed. Repository metadata dates creation to 12 December 2026 at 10:54 UTC. The linked paper commit is dated 23:56 UTC the same day. These are provenance dates, not claims about first discovery.

## Fixed observations

Checked 13 December 2026 for the follow-up. The earlier pair construction is important for interpreting [C004](../research/claims/C004.md).

- F. Honsell and S. Ronchi Della Rocca, [An approximation theorem for topological lambda models and the topological incompleteness of lambda calculus](https://doi.org/10.1016/0022-0000%2892%2990040-P), 1992, [§5, Theorems 7–8 and reference 11](https://www.academia.edu/53878627/An_approximation_theorem_for_topological_lambda_models_and_the_topological_incompleteness_of_lambda_calculus). They credit Morris for contextual theories and D. Scott (private communication, 1984) for representing every lambda theory. Scott's observable uses equality in the theory both for the pair and its components. His context compares a term with a fixed partner. Here the partner is closed by a common prefix. D checks literal equality of syntax, and reaching D inside Peng's channel implements the comparison. E instead freezes one component to recover a directed reduction.
- Peng, [Probes.lean, lines 30 and 107](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Probes.lean#L30-L107) and [Examples.lean](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Examples.lean), pinned above. The channel turns success on Ω A into reachability of X. Saturation concerns stability of that reachability. Example 4.4 supplies the four plain observations in the lower bound.
- For contrast, Kennaway et al. above, Definitions 36 and 46, Lemma 47 and Theorem 48, treat restrictions on relative activity in an infinitary setting. The fixed sets D and E include reducible terms. The new proofs use finite beta reduction throughout.

Searches for contextual lambda theories, relative strong activity and mutual reduction found this antecedent. They cannot establish priority for the particular finite criteria or lower bound.

## Classification of X

Checked 13 December 2026. The classification concerns which X recover beta conversion. Peng's solution to the original five observations is the starting point.

- Peng, Theorem 1.1, Proposition 2.2 and Corollary 2.3 in [First-Visit Trees](https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf). The channel and reduction closure criterion supply the observation results. Compare [response_beta and frame_of_response](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Consequences.lean#L8-L39). Closure of reachability is equivalent by confluence to return from reducts of literal members. [many_iff](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Programs.lean#L62-L86) and [named_order](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Capture.lean#L179-L189) justify the two syntax translations. Rechecked the upstream HEAD against the pinned SHA.
- F. Breuvart, G. Manzonetto and D. Ruoppolo, [Relational Graph Models at Work](https://lmcs.episciences.org/4701/pdf#page=12), 20 July 2018, §2, pp. 11–12. Their general observational preorder compares contextual reachability of a chosen observable set. The head and normal form criteria studied there have different observables. [C007](../research/claims/C007.md) relates two global recovery questions and extracts replacements inside literal members.
- R. Jansana and T. Moraschini, [The Poset of All Logics I](https://moraschini.github.io/files/2021/poset-all-logics-1.pdf#page=4), published online 10 June 2021, Proposition 2.2(i), p. 4 of the linked version. A Leibniz congruence can be tested by agreement of all unary polynomial functions on a designated subset. This is a useful abstract analogy. It does not derive the restriction to replacement sites in X, or the handling of capture, reduction and permanent arguments. Scott's older pair construction is discussed [above](#fixed-observations).

Searches included contextual lambda theories, disjunctive subsets, Leibniz congruences, relative strong activity, positional observations and beta separation. An independent reader checked the antecedents as well. We found no matching theorem for the two conditions on actual members in the sources checked. This does not establish priority.
