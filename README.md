# TLCA 18 · First-visit trees

**Xuyang Peng gives trees for all five observations on finite pure lambda terms.** This repository checks the scope of [Peng’s paper](https://github.com/Galuisss/papers/blob/cc18822984a92e9164c1be892ca2448a6a492eda/first-visit-trees-for-contextual-equivalence-in-the-lambda-calculus.pdf) and [Lean proof](https://github.com/Galuisss/first-visit-trees-lean/tree/8f335ecae545302588613fbad64c0ca75cc20dc6) against [TLCA Problem 18](https://tlca.di.unito.it/opltlca/problem18.pdf).

Take Ω, the term that repeats its own beta step. Both Ω and Ω I fail weak head normalization. Yet Ω I already has top normal form because Ω can never become an abstraction. Now compare Ω I with Ω K, where I returns its argument and K returns the first of two. Four observations agree in every context. Relative activity with X = {I} separates them immediately. The permanent argument matters even though the computation never runs it.

[Five Lean statements](verification/TLCA18.lean) · [Proof guide](research/claims/C001.md) · [Infinite targets](research/claims/C002.md) · [Independent review](reviews/README.md) · [Replay receipt](results/README.md) · [Sources](sources/README.md) · [Status](STATE.md) · [Index](research/INDEX.md)

[Peng’s named theorem](https://github.com/Galuisss/first-visit-trees-lean/blob/8f335ecae545302588613fbad64c0ca75cc20dc6/Interaction/Capture.lean#L197-L199) covers open terms and binding. The [verification run](results/replay.json) checked 75 exact axiom sets. Lean and Nanoda accepted the same 3,553 declarations.

## Check the result

With Git, Python 3.11+ and [Lean 4.36.0](verification/lean-toolchain) on PATH, run from the repository root.

```sh
python3 scripts/check_formal.py
```

This fetches Peng's pinned Git revision in a fresh temporary directory, builds the proof and checks [exact axiom sets](verification/axioms.json). Lean and Nanoda check the same export. A [clean-clone check](docs/reproduction.md) also runs the repository tests.

Inputs and contexts may be open. X is arbitrary. The tree asks for syntax as needed. For relative activity, it can also test dependence on all possible fillings of permanent arguments. The extension permits infinite targets with a published mathematical dependency for strong convergence. The construction need not be computable.

AI-assisted verification using the [frontier research template](https://github.com/mhenglein/frontier-research-template). Credit Peng for the solution.
