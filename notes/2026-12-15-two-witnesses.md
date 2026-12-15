# Two witnesses need not reduce to one at the same degree

15 December 2026 · [A025](../research/approaches/A025.md) · [Issue 92](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/92) · [Q004](../research/questions/Q004.md)

[Lean theorem](../verification/TwoSpectrum.lean#L111) · [Proof revision](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/d59dc8dc4399b9ada5b8d3da7e9a5ac2fdf68c83) · [Internal review](../reviews/two-witnesses.md) · [Verification evidence](../results/two-witnesses.json)

## Claim

Write H = 0′ and B = H′ = 0″. A difference over B has the form A ∖ D with both sets computably enumerable in B. For a table T of pairs of natural numbers write Tᵢ for row i and P(T) for the set of nonempty rows. Code pairs by a computable bijection with computable inverses. Write ⊕ for computable tagged join.

A presentation at S consists of a set G ≡ₜ S computing H and a difference V over B such that V ≤ₜ G and G = P(V). This is [RestrictedProjection](../verification/WitnessSpectrum.lean#L11) before imposing the extra condition on V. Put Two(V) if every Vᵢ has at most two elements.

**Proposition.** There is F incomparable with B such that

    RestrictedProjection Two F
    ¬ RestrictedProjection UniqueWitnesses F.

The first line implies the hypothesis of Q004. Each row has a bound on its positions, zero for an empty row and one beyond its maximum otherwise, as in [FiniteRows](../verification/WitnessGrowth.lean#L119). No effective bound is assumed.

We modify the [C038 construction](2026-12-14-witnesses.md). Its example has no finite-row presentation, so cannot itself answer this question. The new idea is to run many tests of a row without adding the tested points. We need only two successes in the same output row. Three short tests prevent the two reported bits from coinciding or disappearing.

## What breaks for the least witness?

Suppose a row has possible positions a < b. From a graph decision one can test membership at j and the absence of hits below j. This gives the [least-hit graph](../verification/WitnessInfinite.lean#L86) with the right domain, computable in G. Consider instead tracking the current least position during a difference approximation.

| Order of events | Nonempty stages of the row, in order | Selected b, starting from zero |
| --- | --- | --- |
| b enters, a enters, a leaves | {b}, {a,b}, {b} | 0, 1, 0, 1 |
| a enters, b enters, a leaves | {a}, {a,b}, {b} | 0, 0, 0, 1 |
| b enters, a enters, b leaves | {b}, {a,b}, {a} | 0, 1, 0, 0 |
| a enters, b enters, b leaves | {a}, {a,b}, {a} | 0, 0, 0, 0 |

In the first line neither input cell returns after leaving. The selected b does. This defeats that approximation only. For example, one such row alone has a computable final answer. A degree obstruction must deal with *other* enumerations, graphs and representatives.

## Construction and opponents

We construct a table T of width at most two (at most two columns per row) which is a difference over B. Set

    P = P(T),     F = H ⊕ (P ⊕ T).

For every candidate take two B-enumerations A,D and set V = A ∖ D, G = P(V). Include four programs in the candidate. The first three use F to accept respectively

1. z ∈ V,
2. z ∉ V,
3. i ∉ G.

The fourth uses G to accept r ∉ P. Each is a semidecision, required to accept exactly the indicated inputs on its actual oracle. Call this **correctness**. A positive report for a cell z = (i,k) is an acceptance by program 1. A negative report is an acceptance by program 2 on z **or** by program 3 on i. At a hypothetical oracle these are just finite transcripts. They may be inconsistent or absent.

Every competing presentation supplies a candidate with correct programs. Indeed V ≤ₜ G ≤ₜ F gives the first two, G ≤ₜ F the third, and P ≤ₜ F ≤ₜ G the fourth. The difference condition supplies A,D. This is the interface of [Correct](../verification/WitnessReports.lean#L37) and [ticket](../verification/WitnessReports.lean#L125) with [adaptive reductions](../verification/OracleMachine.lean#L125). We will make correctness imply that some Vᵢ contains two distinct cells. We never test whether the programs are total or correct.

## Backgrounds and cost

At each stage we have a finite table and a cutoff m above every row used so far. Start empty with m = 0. An ordinary extension freezes **every entire row** below m, including empty rows. It may put up to two points each on finitely many new rows at or above m. Raise the cutoff past all rows added or queried, decoding every query about P and T. Raise it past every column mentioned as well. This restricts new row indices only. A reserved row can use small column numbers. Never decrease it. The only exceptional edits will be on an attempt's own reserved row, as specified below.

An attempt reserves r = m and raises the cutoff past r. No background includes r. For a background C and setting S, let C[S] denote the table with row r equal to S and all other rows given by C. Simulate the first three programs with

    H ⊕ (P(C[S]) ⊕ C[S]).

On finite C,S this needs only H. A search asks for some finite ordinary extension of the current background and finitely many accepting transcripts with stated, decidable constraints. All settings in one search use the **same** extension. The fourth program, when used, gets a guessed finite binary prefix, with acceptance witnessed using just that prefix. This matches [finite-prefix acceptance](../verification/OracleBase.lean#L13). The search is c.e. in H, uniformly in the finite data already chosen. B decides if it succeeds. On success run the search with H to obtain a certificate. Use a fixed effective order of enumeration throughout. No search asks for eventual membership in A or D.

More explicitly, enumerate codes of finite row lists, the chosen settings and any proposed word, cells, computation lengths and prefix lengths. Check the finite row constraints by list comparison. For each prefix position of a simulated join, decode its tag. For an H query use H. For a domain query search the finite list for that row. For a cell query test list membership. On r use the supplied setting for both kinds of table query. Run the indicated bounded computations, giving program 4 just the proposed binary word. These tests are decidable relative to H. This gives one existential H-test for the rejection word, one for a return pattern and one for each requested singleton. The choice of the next search can depend on the previous B-answer. It introduces no quantification over B-computations inside an H-test.

On installing a certificate, protect every queried row other than r by raising the cutoff. For a prefix computation count every bit of the input prefix as queried. Thus even a negative answer about an empty row remains true under ordinary extensions. For r, we replay the transcript **only at the same setting**. For example, a seed that inspected P(r) = 0 is replayed with r empty. It is never transferred directly to a nonempty setting. Program 4 sees only its word from G, so it can be used on the final G once we prove that word is a true prefix. We will justify below why other exceptional edits cannot spoil a surviving attempt.

**Finite reflection lemma.** Fix a cutoff and the frozen rows other than r. Suppose a width-two background C, possibly infinite, agrees with them. Let finitely many accepted transcripts be given, each with its own width-two setting S of r and oracle obtained from C[S]. There is one finite ordinary extension on the other rows that reproduces all these transcripts at their respective settings.

**Proof.** Take every row below the cutoff except r. Add every row other than r named in a cell or domain query in any of the prefixes. Keep each of these finitely many rows in full from C and omit the other rows. The resulting background is finite because each retained row has at most two points. An answer about any retained cell agrees, and retaining a full row preserves both positive and negative domain answers, even if the witness column was never queried. No omitted row other than r was queried. On r use exactly the setting of that transcript. The H and guessed-word inputs are unchanged. Thus each finite computation has identical inputs. Increase the cutoff to cover the copied rows, points and uses. This proves the lemma.

Consequently a failed finite search rules out the same reports on every such infinite background. This is an existence argument. The construction never has to compute the limit.

## One attempt

Analyze an attempt that is never reset. In each contradiction assume correctness at the actual limit. The initial searches below form one action. Only the two waits can require later actions.

### Obtain a rejection word

With r empty, search for a background extension and a binary word w of length n on which program 4 accepts r. Require a positive report on a specified V-cell in row i for every 1 at i in w. Number positions from zero. For every 0 require program 3 to report that row empty. Only the first three programs see the simulated join. The word need not yet be a true prefix of G.

If this fails, leave r empty and finish. Then r ∉ P, so correctness gives an accepting true prefix of G. For each 1 choose an actual V-witness and its positive report. For each 0 take its empty-row report. Finite reflection contradicts failure. Otherwise install the background and protect the reports with r set to ∅.

### Try to force a return after cancellation

Search over further background extensions for a **single** output cell z with reports positive, negative, positive at successive settings of r in any one line below. The letters a and b denote distinct column numbers when both occur.

| Purpose | First setting | Middle setting | Last setting |
| --- | --- | --- | --- |
| Protect an old 1 | ∅ | {a} | ∅ |
| Distinguish two witnesses | {a} | ∅ | {b} |
| Preserve a hit in the pair | {a} | {a,b} | {a} |

These are special cases of the [C038 cycle](../verification/WitnessPatterns.lean#L20). In each line every point common to the first and last settings also belongs to the middle. No input point can leave and return. The second line allows the **row** to become nonempty twice, which the difference condition on its individual cells permits.

On success install the background, protect all three transcripts and set r to the first setting. Wait until z has appeared in A. Then switch to the middle and wait until z has appeared in D. Finally switch to the last and finish. At each visit inspect the relevant enumeration through the current stage, including events before the wait began.

* A permanent first wait leaves a positive report with z outside A.
* A permanent second wait leaves a negative report with z in A and outside D.
* Completion leaves a positive report with z permanently in D.

Each wait uses a bounded poll on a visit. It cannot delay another priority. In each case the surviving report is on the actual oracle and contradicts correctness. This includes D enumerating z before A.

Suppose the search fails. On **any one** further background, including the final background by reflection, the following inferences now hold.

1. An empty-setting positive excludes a negative on a singleton, by the first line.
2. In a zero row of w the same cell cannot have positives on two different singletons. The protected empty-row report supplies the negative in the second line.
3. A singleton positive excludes a negative on any pair containing that singleton, by the third line.

The first and third conclusions forbid negative transcripts. They do not assert that the same positive computation still runs. On the actual oracle, correctness supplies a negative transcript for every false cell. This is why those exclusions suffice.

### Test singletons and choose at most two

Let q count the zeros of w. In order, for a = 0 through q, search over extensions of the **current** background for a positive report on some zₐ = (iₐ,kₐ) in a zero row of w, with r set to {a} in the simulation. On success install the extended background, freeze the uses and keep the report. Leave the actual r empty throughout these searches.

If one search fails, install just its singleton {a} and finish. Every 1 in w still holds in G. Indeed its earlier witness has an empty-setting positive on the final background. Inference 1 forbids a negative on the actual singleton, so correctness gives membership in V. No 0 can have become a 1. Otherwise a true witness has an actual positive report, and reflection into the background at failure would have made this search succeed. Thus w is a true prefix of G. Program 4 accepts r although r ∈ P, a contradiction. This includes q = 0, even the empty word, since there is then no eligible report for the first search.

Otherwise q + 1 successes have row indices in q positions. Choose a < b with iₐ = iᵦ and install exactly {a,b}. Each hypothetical positive remains available in its original singleton setting on the final common background. Inference 2 gives zₐ ≠ zᵦ, hence kₐ ≠ kᵦ. Inference 3 excludes a negative on either cell on the actual pair. Correctness gives both cells in V. This violates uniqueness.

For example, with w = 101 there is just one zero row. Success for {0} and {1} must report cells (1,u) and (1,v). If u = v, the protected empty-row report between them would pass the second test. If the actual pair loses (1,u), the settings {0}, {0,1}, {0} would pass the third. The same applies to v with the singleton {1}.

**Why sequence matters.** Two independent searches could use opposite answers about an auxiliary cell, one requiring it present and the other absent. There might be no common background. Here each later search starts after freezing all earlier uses. If this prevents a success, the singleton failure argument applies to precisely that more restricted background. No compatibility assumption and no union of unrelated certificates is needed.

## Schedule and limit

Assign each six-tuple of program indices a priority e by computable bijection, with smaller indices taking precedence. Visit priorities 0 through s at round s, in order. On the first visit since reset, start an attempt. Its initial action includes all finite searches up to termination or the first wait. There are finitely many because w, when found, fixes q. At a wait, advance one phase if the relevant event has appeared by round s. Otherwise do nothing. A finished attempt does nothing.

Every start or advance resets all larger indices. Discard their records, **never** their table entries or cutoffs. Abandoned test rows stay exactly as found. No new attempt reuses a test row. Only its live owner can switch it, and only through the chosen line of the table.

By induction on e there are finitely many actions of priority e. After each reset there is at most one start and two advances, and only finitely many higher actions can reset e. Every priority therefore has a last, surviving attempt, possibly waiting forever. An old test row of a higher priority might have been queried. A switch there would reset this attempt. Lower priorities can reserve only rows beyond its protected uses. They can change those later rows, but their final contents still form an allowed extension of each frozen background. This proves the protection and reflection hypotheses used above.

Each row first assigned by an ordinary extension is filled at most once. Each reserved row starts empty and either receives a final singleton or pair, stays empty, or follows a prefix of a line of the table. Each row stabilizes with at most two points. Each cell has at most one interval of presence. The map from a stage number to its finite state is computable in B. This gives no B-decision of the limit. Enumerate all entries and all deletions separately relative to B. Their difference is the limit T. In particular waiting uses bounded simulations with B, never a decision about nonentry in a B-enumeration. For each earlier search, the data chosen using B are finite constants in a search program with oracle H.

## Return to the degree

For the H and T summands of F give each positive input witness 0. For the P summand use the corresponding row of T. This is the [tagged projection](../verification/WitnessDegree.lean#L98). It has domain F, has at most two witnesses per input, and F decides it. It is a difference over B by tagging the two enumerations for T and using H ≤ₜ B. F computes H. In detail, write T = E ∖ D₀ using its entry and deletion enumerations. Use the following two sets of cells, with the same disjoint input tags as F.

| Tagged input and column j | Entry condition | Deletion condition |
| --- | --- | --- |
| H input i | j = 0 and i ∈ H | never |
| P input i | (i,j) ∈ E | (i,j) ∈ D₀ |
| T input z | j = 0 and z ∈ E | j = 0 and z ∈ D₀ |

Both columns of conditions define B-c.e. sets of cells. In the middle row, taking their difference gives T itself. The domain of that part is P, so enumerating P as a difference is never required. This proves the positive line of the proposition with G = F.

If **any** equivalent G and graph V gave the unique presentation, their candidate would be correct and have a surviving attempt. Every outcome above contradicts correctness or uniqueness. This proves the negative line, with no uniformity required across representatives.

**Optional checks on representatives.** Let U denote this tagged graph. Define L(i,j) to mean U(i,j) and no U(i,k) for k < j. The following consequences are not needed for the proof of the two lines.

* Drop the domain component and take J = H ⊕ T. Projection from F gives J ≤ₜ F. The set J is a difference over B, so position zero would work if J computed P. In that case J ≡ₜ F, which we have ruled out. Thus P is not computable from J.
* Keep the domain and take F ⊕ L. Testing U at columns 0 through j gives L ≤ₜ F, hence F ⊕ L ≤ₜ F. Projection gives F ≤ₜ F ⊕ L. If L were a difference over B it would already supply a unique presentation of F. Hence for this example **no** choice of the two B-enumerations works for L. Encoding more F-computable data cannot evade the argument over all G.

By [C037](../research/claims/C037.md) and [realizeProjection](../verification/TLCA18.lean#L446) a single primitive recursive X realizes the degree of F. Agreement quantifies over all finite pairs of pure terms, including open terms, and all named one-hole contexts with capture. The observation is reachability by ordinary beta reduction of a root-active term applied to zero or more arguments in X. Both adaptive reductions hold. The primitive recursive map to closed pairs sends membership to **disagreement**. The two-witness restriction is on a numerical presentation of the degree, not on separating contexts or on the compilation of the parameter.

If F were comparable with B, [comparableUnique](../verification/WitnessSpectrum.lean#L34) applied to this occurrence would give a unique presentation. Thus F is incomparable with B. This completes the proof.

## Scope of the check

To check the argument, start with [the presentation conditions](../verification/WitnessSpectrum.lean#L11) and [the four reports](../verification/WitnessReports.lean#L37). For each line of the three-setting table, check the input cells for a return and the three possible stopping phases for a false output. In the failure branch, check that the same background supplies every report used in one inference and that correctness is invoked only at the limit. Finally check both directions between F and the proposed G.

This one bounded example refutes the universal implication in Q004. It gives no classification of arbitrary finite-row presentations. Xuyang Peng's [original tree characterizations](../research/claims/C001.md) concern a separate question.

## Correspondence with Lean

The [formal theorem](../verification/TwoSpectrum.lean#L111) proves both sides of the separation and incomparability for a single degree. The formal construction differs from the presentation above in three inessential choices.

1. [Loop](../verification/TwoReports.lean#L11) allows every triple with at most two points **per setting** whose endpoints intersect inside the middle setting. It includes each line of the table. The union of all three settings need not have size two. The [no-return proof](../verification/TwoState.lean#L136) is per cell. The theorem bounds simultaneous cardinality in each row, including at the limit.
2. [finishExists](../verification/TwoChoice.lean#L21) derives a contradiction from a list of n + 1 distinct zero positions in a word of length n, using the weaker bound q ≤ n. It proves that a finite certificate exists. The actual [selector](../verification/TwoCost.lean#L83) searches for a successful output **together with its stage**. Minimizing an eventual output alone would risk another jump.
3. The [run](../verification/TwoState.lean#L24) visits priority L(t) at time t, the left projection of a pairing. This visits every priority arbitrarily late. [Finite injury](../verification/TwoLimit.lean#L87) uses the bounded, strictly increasing register phase rather than counting waits.

[Finite reflection](../verification/TwoBoxes.lean#L97) uses a finite subtable that preserves the queried cell and row answers. The [protected rows](../verification/TwoLimit.lean#L105) are fixed in full. [finishFails](../verification/TwoReports.lean#L87) uses the actual oracle for correctness and restored settings to contradict the failed triple search. [defeats](../verification/TwoAttempts.lean#L162) covers every final attempt, including permanent waits. [tableCost](../verification/TwoRun.lean#L107) supplies the two B-enumerations. [noUnique](../verification/TwoSpectrum.lean#L63) instantiates the candidate at an arbitrary equivalent representative.

For a full replay from the repository root with the pinned toolchain, run `LEAN_NUM_THREADS=1 python3 scripts/check_formal.py`. The script fetches the pinned upstream proof, checks the axiom lists and replays the export in Lean and Nanoda.
