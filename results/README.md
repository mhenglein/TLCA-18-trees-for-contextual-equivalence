# Replay evidence

[Clean checkout receipt](replay.json) for [12b50d3](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/12b50d3e9238456b9bf965ae9777ed54a43c22c4). This combines the reproduction receipt and the last JSON line of formal.log. It retains source hashes for the verification files and runner. The export hash identifies this run, with no assumption that export order is portable.

Read the **formal** and **gate** fields. The template uses INFRASTRUCTURE_ONLY for an empty experiment suite, independently of the formal verdict. There are no empirical experiments.

- 29 infrastructure tests passed.
- 65 upstream and 10 local [axiom reports](../verification/axioms.json) matched exactly. All five local specializations use propext, Classical.choice and Quot.sound. No additional axiom was permitted.
- Peng's ExportRoots enumerated 1,237 safe project declarations. Lean and Nanoda accepted the same 3,553 declarations including dependencies and the ten local scope checks.

Run `python3 scripts/reproduce.py --formal --output ../TLCA-18-replay` in a clean checkout, choosing a new output path. Requires GitHub access, Git, Python 3.11+ and Lean 4.36.0 with its bundled checker tools. No mathlib or separate Nanoda installation.
