# Independent readings of the Turing degree result

13 December 2026 · [Formal reading, issue 59](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/59) · [Paper reading, issue 60](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/60) · [Paper](../output/pdf/turing.pdf) · [Proof receipt](../results/turing.json)

The reviewers were separate read-only AI agents without authorship of the proof. This is internal review. No external academic review or assessment of priority is implied.

## First reading from the original and the paper alone

A fresh reader at f591b62 inspected [problem 18](https://tlca.di.unito.it/opltlca/problem18.pdf) and the Turing manuscript without opening Lean or earlier reviews. They reconstructed the recurring-depth test, Church driver, finite-path parity, strictness from two relative enumerations and the worked example. They withheld approval over the clock step, and flagged capture, notation and the scope of the degrees.

**Disputed clock step.** The reader believed the body under the vacuous binders could only loop. For H = λr.λz.r r, the root step on H H gives λz.H H. Full beta reduction permits this step under any existing binders, inside a frame argument. H is itself normal. Thus every step increments the count exactly once. Compare [tick and advance](../verification/Complexity.lean#L24), [uniqueTick](../verification/Complexity.lean#L34) and [clockRed](../verification/Complexity.lean#L55). The manuscript now displays the substitution and its invariant on p. 3. This addresses a reading issue without changing the proof.

**Connectivity and oracle scope.** The first reconstruction also inferred that equality coincides with connectivity and that the second jump supplies the mark bits. Neither stronger statement is used. Equality implies connectivity. Two connected marks with distinct bits already disagree in the empty context. The supplied oracle S reads the bits and computes the second jump, which handles path existence and the final Π₂ test. The strict cases preclude recovering all the bits from the second jump. Pages 1, 3 and 4 now make these distinctions explicit.

**Tags and indices.** Variable tags are inert in a literal root frame. They need not persist through arbitrary capture. After a surrounding reduction the proof uses [simulation](../verification/DegreeLink.lean#L90) and examines the linked mate of each actual hit, as [passMark](../verification/MarkFrame.lean#L65) requires. Pages 1–3 now spell out the finite reading, the index e on the program, and the limited scope of the realization result.

**Reassessment.** The same reader checked [5ab83f2](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/5ab83f249f38ced152b6013c7074b36528ce11b4) and withdrew the clock objection. They verified the direction of connectivity and the division of work between S and the second jump. They still found the link argument compressed. [Revision a03c6c7](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/a03c6c75549d40cbdd181106746b12ba3347ff40) adds a full appendix on linked substitution, capture, rigidity, step matching, the root case and induction on the length of a witness.

## Independent source and Lean reading

A different reader examined the original, Peng's sources at 8f335ec and this project's [formal revision 116bc17](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/tree/116bc17949ffc895ae24ddb4af6066558fa00b0b). The reading was static. The integrator ran the kernel replay separately.

* [agreementAt and agreement_eq](../verification/TLCA18.lean#L114) cover total decoding on both entries of every input pair, ordinary beta and the [named capture theorem](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Capture.lean#L189). Only the fourth observation varies. The reduction from S uses closed inputs. The reverse algorithm covers every pair.
* [Adaptive decisions](../verification/OracleMachine.lean#L127) require the correct one of two answers on each input, with no opposite answer at any time. Queries have unbounded use and may depend on the entire history. [jumpHalting](../verification/OracleMachine.lean#L170) works uniformly over all oracles. [groundDecision](../verification/OracleMachine.lean#L186) checks the empty oracle. The reviewer requested an explicit distinction between formal simulation and conventional tape encoding. Page 6 states this distinction.
* The reader traced finite injury, stabilization, diagonalization against every program, both directions of strictness, and the no-path case of [viaPath](../verification/TuringBound.lean#L40). A guess about finitely many oracle answers is accepted only with correct evidence for each answer.
* [manyOneContrast](../verification/TLCA18.lean#L143) keeps the older example at 0″. [realizeDegree](../verification/TLCA18.lean#L158) assumes a Σ₃ set computing 0″. The next two statements are unconditional. The reader reported no formal scope blocker. See the [related many-one reading](degrees-publication.md).

## Verification

The combined replay used fresh upstream and local sources. Lean and Nanoda accepted 6,638 declarations. All 1,205 exact axiom sets matched, including all 139 added roots. The headline theorems use only propext, Classical.choice and Quot.sound. No additional axiom of computability, priority, realization or transfinite convergence enters these statements. The [publication check](../results/papers.json) is separate from the formal verdict.
