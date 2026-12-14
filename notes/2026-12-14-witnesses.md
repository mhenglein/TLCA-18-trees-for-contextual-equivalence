# A degree requiring infinite rows

14 December 2026 · [A024](../research/approaches/A024.md) · [#82](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/82) · [#79](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/79)

This is an ordinary proof. The numerical construction uses no facts about terms. We use [C037](../research/claims/C037.md) only to realize its degree and [C033](../research/claims/C033.md) to place the example outside the upper cone.

## Statement

Write H = 0′ and B = H′. A *difference over B* is a set A ∖ D with A and D computably enumerable in B. For a table T on pairs of natural numbers, write P(T) for its set of nonempty rows. We construct a difference T over B. Put

    P = P(T),        F = H ⊕ (P ⊕ T).

Then for every G of the same Turing degree as F, if V is a difference over B, V ≤ₜ F and G = P(V), infinitely many rows of V are infinite. In fact the construction can also allow G = K ∪ P(V) for an arbitrary K c.e. in B, as shown separately below. A row is infinite if it has elements above every natural number. Cells and oracle queries are coded by a fixed computable pairing with computable inverses.

Here is why the quantifiers matter. Each positive input to F already has a least witness computable using F, once we give the projection below. This says nothing about whether the graph of that choice remains a difference over B. And a bad choice of enumeration stages for one graph cannot rule out a different graph. We attack all proposed graphs, domains and reductions.

## Exact realization

For the H and T parts of F use just witness 0 on positive inputs. For the P part use T itself. Disjoint computable tags give a single difference over B, since H is decidable in B and the same two enumerations for T can be used on both copies. The graph is computable from F. Its domain is literally F. Thus [C037](../research/claims/C037.md) gives a primitive recursive X for which disagreement on all finite pairs computes F, even via a primitive recursive map to closed pairs, and F decides that whole disagreement problem. Agreement has the same Turing degree. We have not joined B to F.

Conversely, any projection meeting a stronger witness condition and the original hypotheses is already a C037 projection. These strengthenings can only shrink the spectrum. Uniqueness implies a bound on all positions computable by the domain when it decides the graph. Test the domain first and return zero on a negative input. On a positive input scan the graph until its unique hit. A uniform cardinality bound greater than one need not give this stopping rule. All these conditions imply finite rows. A bound computable by the domain on just *one* hit is automatic, by the same search even without uniqueness.

For example, take all even numbers and the odd copy of H as the domain, with position zero on every positive row. In row 2n add position t+1 if the nth H-oracle machine on n halts after exactly t steps. The graph is H-decidable, so also a difference over B. Each row has at most two hits. A domain-computable bound on all positions of this graph would decide the jump of H by finite search, which is impossible. Deleting the extra hits gives a different presentation at the same degree.

## Requirements

For each tuple of programs and enumerations test the following assertions together.

* V = A ∖ D for the two given B-enumerations. Programs with oracle F report V(z) and its negation, and report negative answers for G(i). Take G = P(V).
* A program with oracle G accepts exactly the complement of P.

An acceptance means a finite computation. Two opposing semidecisions for V suffice. We need both the implication from a reported answer and the existence of a report for each true answer. Every putative representation at the degree supplies such a tuple, since P ≤ₜ F ≤ₜ G and G ≤ₜ F. The requirement is met if any assertion fails or some row of V is infinite. We never need to decide totality. Call a report for V(z) positive. Either a reported negative on z or a reported negative on its row in G counts as a negative report for z.

### Tables and searches

At any stage only finitely many cells are present. A global cutoff m exceeds every row and column used so far, including abandoned ones. It also covers every row and column consulted in the finite computations protected so far. An ordinary extension can add points on new rows numbered at least m. On older nonempty rows it may add points only in columns at least m. Older empty rows stay empty. Increase m to cover all points and uses before yielding. Such extensions preserve all old cell answers in the square and all old nonemptiness answers below m. Only the owner of a test row may change it exceptionally, in the ways specified below.

An existential search over finite extensions for finitely many accepting computations is c.e. in H. Finite tables give both the table and its row answers effectively, leaving just the H part of the oracle. The same holds for several hypothetical settings of one row on the same background. B decides whether the search can succeed, and on success we take a finite certificate. This decision never concerns the outcome of a B-enumeration. A negative search applies to infinite continuations too. Any putative finite transcripts can be copied to a finite extension by retaining the old points, the queried positive cells and one witness per queried positive row. Dropping other points cannot make a negative answer false. For a common background take the union of the finitely many required points. Use the same argument on a hypothetical row, retaining any specially required points. For a triple as below, include in the middle setting every point common to the two retained endpoints. These points belonged to the original middle setting.

### The test at a fresh row

Fix a requirement e and a fresh row r. Move the cutoff past r immediately, even if a search fails. Background extensions always exclude r. Until we finish the initial searches the row is empty. Search for a finite background and a finite binary word w on which the last program accepts r without asking outside w. For each 1 of w require a particular V-positive report in its row. For each 0 require a reported negative for that row in G. If this is impossible, leave r empty forever. Under the assertions there would be such a transcript in the limit. If successful, install the background and protect these uses. Write n for the length of w. All those computations will still hold with r set back to empty, provided this attempt survives.

Now search through further finite backgrounds and three finite settings S₀, S₁, S₂ of r with

    S₀ ∩ S₂ ⊆ S₁.

Ask for positive, negative and positive reports for one and the same bit z, respectively. The three computations use the same other rows. This search is again decided by B. It allows empty settings, equal settings and inconsistent proposed machines.

If found, install the background and S₀, reserving the whole triple and its uses below the cutoff. Wait for z to enter A. Once it does, replace r by S₁ and wait for z to enter D, counting entry even before the wait. Then replace r by S₂ and finish. Each permanent wait already contradicts the assertions. In the first case z is missing from A despite a positive report. In the second case z is in A and outside D despite a negative report. After both moves z is permanently in D despite a positive report. New tail points on a nonempty waiting row do not affect the reports. They may be discarded on replacement. The displayed inclusion prevents any cell from leaving and returning.

If the search fails we have the following two rules, for every common background extending the one fixed at the failed search, including a limit background by finite reflection.

1. A positive report in a setting S precludes a negative report in any setting containing S. Otherwise use S, the larger setting, S.
2. A bit in a zero row of w cannot have positive reports on disjoint settings. Otherwise use those settings separated by the empty setting, on which the pinned row-negative report still holds.

These rules concern possible finite reports. There is no assumption of correct answers or even termination at hypothetical oracles. Place one fresh point in r now, so that all intervening computations see a nonempty row during growth.

### Growing the row

Each child of e makes one test. At the current cutoff m, search for a finite ordinary extension on the other rows and a nonempty finite block J of columns at least m such that, **with r replaced by J alone**, there is a positive report for a bit in a zero row of w. The old contents of r are temporarily ignored in this simulation.

If impossible, replace r by the singleton {m}, discard all earlier points of r and stop this attempt at the priority of e. Preserve the full current cutoff. Future ordinary extensions keep r nonempty and confined to columns at least m. If the assertions hold, no zero of w can be positive in G by the failed search and finite reflection. No 1 of w can be lost either. Its fixed positive report on the empty setting precludes a negative report in the final setting by rule 1. Hence w is correct for G and the last program accepts r although r belongs to P. This argument works also for n = 0 and for a word with no zeros.

If successful, install the extended background, **add** J to r, and increase the cutoff past all uses and points. The report is preserved for the hypothetical setting J alone. The actual setting contains J. We do not assume the program itself is monotone.

Suppose infinitely many children have permanent successes. Their blocks are disjoint, and their hypothetical reports hold on the very same final background. Rule 2 makes the reported bits pairwise distinct. Rule 1 and the assumed decision of V force each such bit to belong to V in the final table. Infinitely many bits lie in the first n rows, so some row is infinite.

## Scheduling and verification

Use a computable bijection between pairs (e,k) and ranks, increasing in k for fixed e, with smaller ranks served first in case of conflict. Rank (e,0) is the base. Ranks (e,k), k > 0, are its children. Visit each rank infinitely often by a computable schedule. On a base visit initialize it if needed or advance a wait if possible. A child acts once while enabled by a growing base and not yet successful since its last reset. All finite searches terminate relative to B. Waiting never blocks other visits.

An action of rank p resets all ranks larger than p and clears their local records. Keep the current table, including the rows of abandoned attempts. They are subject to ordinary extension only. A successful child acts at its own rank. A failed child acts at its **base** rank, stops that growth, and resets everything below that base in priority. This prevents an intervening computation relying on the old row from surviving its replacement. Initializations and changes of waiting phase are base actions. A visit with no change causes no reset.

By induction on rank, each rank acts finitely often. Between consecutive higher actions a base starts once, changes phase only a bounded number of times and can be stopped by a child only once. A child has at most one success between higher actions. A failure is charged to its base. This proves the induction even if a lower rank calls back much later. After the last higher action a base receives a final attempt. A permanent wait yields the stated contradiction. If growth never stops, each child eventually succeeds permanently after the last action above that child. In particular, the construction does not give every successful addition the priority of its base. Doing so could starve every later requirement.

For a surviving search or computation, a later exceptional change to an already used row by a higher priority would have reset it. A lower priority can use only fresh rows for new exceptional changes. Ordinary additions preserve protected uses. For a surviving child the exception is the continued growth of its own base row, simulated in isolation as described above. The original failed triple search remains valid on the other rows because all later test rows are fresh relative to its cutoff. If a later fresh row is eventually empty, omit it when reflecting finite computations. Global cutoffs never decrease.

Every individual cell has at most one interval of presence. A new point in an ordinary extension is beyond all earlier uses. A test row is fresh. During growth it only acquires points until the possible final switch to a disjoint singleton. During a triple test the displayed inclusion applies, and extra tail points never occur in a later reserved setting. Once a row is abandoned all future additions are fresh. Thus enumerating entries and deletions gives two B-enumerations with difference T. All row answers stabilize too. A row with two intervals of nonemptiness must follow nonempty, empty, nonempty in a triple. It ends nonempty if the second interval occurs. Therefore P, and hence F, have B-computable approximations starting at zero with at most three changes per input. In particular F ≤ₜ B′, by deciding the three possible change events.

A finite set of exceptional infinite rows could be hardwired and each replaced by {0}. This preserves the domain, graph reduction and difference property without any effective procedure to find those rows. So there must be infinitely many infinite rows.

## Location and limits

If F ≤ₜ B then F itself is a difference over B and position zero suffices. If B ≤ₜ F then [C033](../research/claims/C033.md) applies to the projection above by taking the extra disjunct empty. It gives a singleton graph, again impossible. Thus F is incomparable with B and strictly between H and B′. The example has a three-change representative over B but no two-change representative over B, counting changes from zero. Indeed the first and second changes would enumerate a difference presentation. No priority claim about the general difference hierarchy is intended.

For comparison, a bound on all positions computable from H ⊕ V in a C037 presentation is equivalent **at the degree level** to a difference representative. Indeed, finite search gives G ≤ₜ H ⊕ V, the reverse reduction follows from the hypotheses, and the join is a difference. Conversely position zero suffices for a difference. In fact even a bound computable in H ⊕ V on one hit per positive row suffices for that search. This reasoning cannot replace H ⊕ V by G in the bound, since the desired reduction would then use its own answer.

## Optional extra disjunct in C031

Even the stronger output allowance G = K ∪ P(V), where K is c.e. in B and may be undecidable from F, can be included by putting its index in every requirement. Make the following changes to the same construction.

* Obtain w using both signs of G computed in F, without demanding positive V certificates. For each 1 of w in turn, if its index has entered K by the current stage continue. Otherwise use B to decide if a positive V report can be obtained in that row on an extension still leaving r empty. On success install that finite extension. On failure keep r empty and wait for the row index to enter K. A permanent wait would leave a positive G report with neither disjunct true. Each completed step or phase change is a base action. There are finitely many per attempt because w is fixed.
* A row-negative G report is still enough for a negative V report. The triple search and its successful branch are unchanged. In the growth branch, including after a failed child, test the entire enumerated prefix of K at every base visit for any index of a zero in w, including earlier entries. If this happens, replace r permanently by the empty row at base priority. This forces a false negative G report with r empty. There is at most one such action per attempt. If it never happens, K cannot account for any gain in those rows. A 1 supported by K stays true. All other arguments apply.
* The monitor is needed only after the triple search fails. Clearing the growing row or its final singleton adds no second interval of nonemptiness. We never ask B to decide nonentry in K.

Taking K empty gives the pure conclusion. The constructed input itself meets C037, hence also C031. This answers the universal normalization question for C031 inputs without deciding the converse from an arbitrary C031 input to unrestricted attainability.
