# Replay evidence

## Complete classification

[Clean replay](hits.json) at [7cf14b0](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/7cf14b06d327c78af4ca11337ed4e9e2a32b1f64) on 13 December 2026. From a clean checkout run `python3.12 scripts/reproduce.py --formal --output ../TLCA-18-hits-check` with a new output directory. I matched all 364 input digests to the Git archive and retained the 172 proof, toolchain and checker digests. All 29 tests and 1,953 axiom comparisons passed, including 137 additions. Lean 4.36.0 and Nanoda checked 7,768 declarations. The receipt records both kernel verdicts and the export digest. The separate status `INFRASTRUCTURE_ONLY` reflects the empty computational experiment registry. See the [review](../reviews/hits.md), [paper builds](papers.json) and [public integration record](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/89).

## A projection with no separate enumerable alternative

[Clean replay](mixed.json) at [d901910](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/d901910cecaedd874d20a1c0b979037137c89149) on 13 December 2026. Run `python3.12 scripts/reproduce.py --formal --output ../TLCA-18-mixed-check` with a new output path. All 343 hashes matched the Git archive. We retained 157 proof, toolchain and checker inputs. The gate, 29 tests and 1,816 exact axiom comparisons passed, including 42 new comparisons. Lean 4.36.0 and Nanoda checked 7,581 declarations. The status `INFRASTRUCTURE_ONLY` refers to the absence of computational experiments. See the [review](../reviews/mixed.md) and [integration record](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/85).

## Exact classification below the second jump

[Clean replay](tags.json) at [1043423](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/10434232b1dd799a89e9cc441d4edebbd6e1edfe) on 13 December 2026. Run `python3.12 scripts/reproduce.py --formal --output ../TLCA-18-tags-check` in a clean checkout with a fresh output path. The gate, 29 tests and formal checks passed. All 329 file hashes matched the Git archive. We retained 150 proof, toolchain and checker inputs. All 1,774 axiom sets matched, including 127 additions. Lean 4.36.0 and Nanoda checked 7,517 declarations. The separate status `INFRASTRUCTURE_ONLY` records that there are no computational experiments. See the [review](../reviews/tags.md) and [integration record](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/81).

## Exact classification above the second jump

[Clean replay](cone.json) at [0cbe141](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/0cbe141ca01f3207a39e2e40e65f0a167b8e7f79) on 13 December 2026. Run `python3.12 scripts/reproduce.py --formal --output ../TLCA-18-cone-check` in a clean checkout with a fresh output path. All 29 tests passed. The formal check and the gate passed. We matched all 311 file digests against the Git archive, retaining 139 proof, toolchain and checker inputs. All 1,647 axiom sets matched, including 158 new ones. Lean 4.36.0 and Nanoda checked 7,325 declarations. The empty experiment registry accounts for the separate `INFRASTRUCTURE_ONLY` status. See the [review](../reviews/cone.md) and [integration record](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/76).

## Two relative enumerations

[Clean replay](enumerations.json) at [6f50807](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/6f5080795babc2ada959cc9b2db27581b159072f) on 13 December 2026. Run `python3.12 scripts/reproduce.py --formal --output ../TLCA-18-enumerations-check` in a clean checkout. All 29 tests and both the formal and infrastructure checks passed. We matched 289 source hashes against Git. The compact receipt retains 123 proof, toolchain and checker inputs. All 1,489 axiom sets matched, including 44 new declarations. Lean 4.36.0 and Nanoda checked 7,092 declarations. The experiment suite is empty, which accounts for the separate `INFRASTRUCTURE_ONLY` status. See [the review](../reviews/enumerations.md) and [issue 75](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/75).

## Journal articles and standalone sources

The [journal edition](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/578ec2b6fbe0ce62a2e3a765b3a1365c667adfe3) has fourteen articles. From a clean clone, `python3.12 paper/package.py` reproduced the [fourteen-paper ZIP](https://raw.githubusercontent.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/0768c99da234574e905c08f853c3d6072da85fe6/output/TLCA-18-sources.zip). From the unpacked folder alone, `python3.12 paper/build_tex.py --cached` rebuilt all 94 pages sequentially with Tectonic 0.17.0. Every PDF matched its committed copy byte for byte. The [receipt](papers.json) includes both the TeX and PDF hashes and the archive digest. The [review](../reviews/journal.md) records page and link checks, manuscript comparisons and corrections. All 119 inputs of the preceding proof audit matched. See [issue 66](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/66) for the integrated SHA and public readback.

## An excluded Turing degree

[Clean replay](projection.json) at [fde7f86](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/fde7f862928ac19a1add2e0fae9e87e35dbf7f94) records 119 proof and checker input hashes. Run `python3 scripts/reproduce.py --formal --output ../TLCA-18-projection-check` from a clean checkout with a fresh output path. All 29 tests passed. All 1,445 axiom sets matched. Lean 4.36.0 and Nanoda accepted 7,023 declarations. The formal verdict is `PASS`. No computational experiments were registered. See [review and limits](../reviews/projection.md).

## Sharp bounds and the first interval

[Clean replay](spectrum.json) for [b93c1be](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/b93c1be31bacfb1431916c5c6ef7b7f5688da816) with the 108 proof and checker input hashes. Run from a clean checkout with a fresh output path.

```sh
python3 scripts/reproduce.py --formal --output ../TLCA-18-check
```

All 29 tests passed. All 1,294 axiom sets matched. Lean 4.36.0 and Nanoda accepted 6,774 declarations. The checker imports Peng at 8f335ec. The formal verdict is `PASS`. The separate `INFRASTRUCTURE_ONLY` summary means there were no registered computational experiments. The results use proofs throughout.

## Adaptive degrees and academic revision

[Clean replay](turing.json) for both degree papers at [116bc17](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/116bc17949ffc895ae24ddb4af6066558fa00b0b), 13 December 2026. On macOS arm64 with Python 3.12.5 and Lean 4.36.0 we ran

```sh
python3.12 scripts/reproduce.py --formal --output ../TLCA-18-turing-check-116bc17
```

All 29 tests and the formal gate passed. No registered experiments were scheduled. The resulting summary label `INFRASTRUCTURE_ONLY` is separate from the `formal` field, which reads `PASS`. The 65 upstream and 1,140 local axiom sets matched exactly, including all 139 new entries. Lean and Nanoda accepted the export of 6,638 declarations. All 234 source hashes were compared with the Git revision. The compact receipt retains the 102 verification and runner hashes, plus the final export report. See the [paper checks](papers.json), [many-one review](../reviews/degrees-publication.md), [Turing review](../reviews/turing.md) and [release record in issue 50](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/50).

The [twelve-paper clean build](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/91d53560f56dc46ae07a961ddf81f1ae5ae0a17e) used Tectonic 0.17.0. Every compiled file matched its tracked PDF byte for byte. The final [Turing appendix](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/a03c6c75549d40cbdd181106746b12ba3347ff40) changed just that paper and its PDF, which were checked separately. The final 57 pages contain 434 link annotations matching their LaTeX. We checked 319 distinct pinned project links and 33 pinned Peng links against source objects and line ranges. All 14 external destinations outside the project returned HTTP 200 or 206. The paper now links Friedberg through the open archive after an automated request at the publisher returned HTTP 403. In that edition the comparison PDF at `output/pdf/trees.pdf` had SHA-256 `9f8b52c6896429658d9b2ea72021580cd12f917e807b8351070a150eaf932e2a`.

## Intermediate many-one degree and first publication audit

[Clean replay](degrees.json) at [f76d619](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/f76d619e0583db4dccf7ebcde15e29e01c1a7c3f) on 13 December 2026. On macOS arm64 with Python 3.12.5 and Lean 4.36.0 we ran

```sh
python3.12 scripts/reproduce.py --formal --output ../TLCA-18-degrees-check-f76d619
```

All 29 tests, the formal check and the gate passed. There were no experiments to run. This explains the infrastructure-only summary label. The formal verdict is separate. The 65 upstream and 1,001 local axiom sets matched exactly. Of the 92 additions, one used no axioms, one used propext and Quot.sound, and the other 90 used these plus Classical.choice. Lean and Nanoda accepted the same export of 6,230 declarations. All 215 source digests matched the pinned revision. The compact receipt retains the 84 proof and runner hashes and adds the final export report. The [publication evidence](papers.json) and [scope review](../reviews/degrees.md) are separate.

## Tree comparisons and the ten earlier paper editions

[Clean formal check](ber.json) at [b614548](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/b61454872278c143de3e789a777009b7272dd994), 13 December 2026. Lean 4.36.0 and Nanoda accepted 6,044 declarations. All 65 upstream and 909 local axiom sets matched, including the 236 new roots from the comparison development. All 29 repository tests, the formal check and the gate passed on macOS arm64. No experiments were registered. The receipt retains all 75 proof and runner hashes. Its infrastructure status describes only the empty experiment suite. Read the formal and gate fields separately.

Run `python3 scripts/reproduce.py --formal --output ../TLCA-18-ber-check` with the pinned Lean on PATH, Python 3.11+, GitHub access and an unused output path. The [review](../reviews/trees.md) separates what the kernels checked from the ordinary oracle analysis.

At that revision the [publication record](papers.json) covered ten editable sources, the style, builder and matching PDFs. All ten papers were rebuilt from a clean checkout at 7674a51. Fresh checkouts at d92d70f and 8cc7744 reproduced the updated comparison paper after each review change. All matching PDFs were byte-identical in that environment. We checked all 41 rendered pages and the 330 PDF link annotations. See [build instructions](../paper/README.md) and [issue 41](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/issues/41) for default branch readback.

## Numerical completeness and combined proof check

The [clean replay](indices.json) at [5ce355d](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/5ce355df1fa7d36d8e62038c9a9207e12e1e082a) covers every proof through [C019](../research/claims/C019.md). On 13 December 2026 all 29 repository tests, the formal check and the gate passed on macOS arm64. Lean 4.36.0 and Nanoda both accepted 5,444 declarations. Exact axiom sets matched for 65 upstream and 673 local declarations. [TLCA18.classical_index_complete](../verification/TLCA18.lean#L110) uses only `propext`, `Classical.choice` and `Quot.sound`. The [review](../reviews/indices.md) records what these checks cover.

Run `python3 scripts/reproduce.py --formal --output ../TLCA-18-index-check` in a clean checkout with the toolchain on PATH and a fresh output directory. The compact receipt retains hashes for all 49 proof inputs and runner files, plus the final formal report. No experiments were registered. The template reports that empty experiment scope separately from the passed formal check.

## Closed program criterion

The [clean checkout](effective.json) at [fa6b41b](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/fa6b41ba4ad9a6d72ffa47867d64d36eac84fde8) includes every proof through [C016](../research/claims/C016.md). On 13 December 2026 the 29 repository tests, formal check and gate passed on macOS arm64. The exact axiom sets matched for 65 upstream and 445 local declarations. Lean 4.36.0 and Nanoda each accepted the same 4,918 declarations. The receipt gives the commands, source hashes and export digest. No experiments were registered. The [review](../reviews/effective.md) covers both directions of the criterion.

## Closed search representative

[Combined replay](realizer.json) at [ccc3fa4](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/ccc3fa46b018024f8377a0791d09834d46e65d97), 13 December 2026. The 29 tests, formal and gate checks passed on macOS arm64. Lean and Nanoda accepted 4,882 declarations. All 491 exact axiom sets matched, 65 upstream and 426 local. See the [review](../reviews/realizer.md) and [joint statement](../verification/UnboundedSearch.lean#L144).

## Shared simulation and uniform size

[Combined replay](unification.json) at [b4b089d](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/b4b089da0b9cafaf4c3ced50224fda428f28d083), 13 December 2026. Clean clone on macOS arm64. All 29 tests, formal and gate checks passed. Lean and Nanoda accepted the same 4,711 declarations. The 401 exact axiom reports include 65 upstream and 336 local declarations. [Review](../reviews/unify.md) describes the comparison of all earlier statements and the constructor change.

## Representation by decidable parameters

[Combined replay](representation.json) at [d49080c](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/d49080c4101b425effb49ce4c240fb89027802d7), 13 December 2026. All 29 tests and 384 axiom reports passed. Lean and Nanoda accepted the same 4,685 declarations. Formal and gate checks passed. See [scope and review](../reviews/representation.md) for the mathematical interpretation of the Boolean programs.

## Replacement costs

[Combined replay](sites.json) at [bfef0a0](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/bfef0a06833e5b19393496775071e22795f0f06b), 13 December 2026. All 29 infrastructure tests, 337 axiom audits and both checks of the 4,539 exported declarations passed. The formal and gate fields report PASS. No experiments registered. See [review and scope](../reviews/sites.md).

## Recognition and complexity

[Clean checkout receipt](boundaries.json) for [fdf6a58](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/fdf6a585828c53ae982f3deaacbff0114551a1b4), 13 December 2026. All 29 infrastructure tests passed. The formal check and gate passed on macOS arm64. The runner audited 272 axiom reports, comprising 65 upstream and 207 local roots. Lean and Nanoda accepted the same 4,246 declarations. There are no empirical experiments. As in the classification receipt, the digest list covers proof inputs and the runner. See [C011](../research/claims/C011.md) for the external representation theorem and the distinction between formal statements and program indices.

## Classification of X

[Clean checkout receipt](classification.json) for [a49d229](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/a49d2297466d8032fc0c7d254fba1136a012717d), 13 December 2026. The formal check and gate passed on macOS arm64. The 29 infrastructure tests passed. There are no empirical experiments. As with the earlier receipts, the compact JSON retains the runner and verification input hashes, the reproduction verdicts and the formal runner’s final JSON.

- 187 exact axiom reports matched, including 62 additional local statements. The [ordinary beta theorem](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/blob/a49d2297466d8032fc0c7d254fba1136a012717d/verification/TLCA18.lean#L70) uses propext, Classical.choice and Quot.sound.
- Lean 4.36.0 and Nanoda accepted the same export of 3,778 declarations, including dependencies. The local export included 122 roots in addition to 1,237 upstream roots.
- The [review](../reviews/classification.md) records independent readings of the definitions and proof. The [paper](../output/pdf/classification.pdf) links to the checked sources. The command below checks the current checkout. Use the revision in the receipt for a historical comparison.

## Two fixed tests and the lower bound

[Clean checkout receipt](universal.json) for [bc932f4](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/bc932f48d7693d0c7b7b0671b979db3d8ff79df7), 13 December 2026. The formal check passed on macOS arm64 with Lean 4.36.0. All 29 infrastructure tests passed. The receipt combines the reproduction fields, proof input hashes and the formal runner’s JSON output. Check the recorded revision for exact historical inputs.

- All 125 exact axiom reports matched, including 50 additional local statements. The permitted set remains propext, Classical.choice and Quot.sound.
- Lean and Nanoda accepted the same export of 3,661 declarations, including dependencies. The [source review](../reviews/universal.md) covers the meanings of the statements.
- No research experiments are registered. Use the formal and gate verdicts as explained below.

## Original scope audit

[Clean checkout receipt](replay.json) for [12b50d3](https://github.com/mhenglein/TLCA-18-trees-for-contextual-equivalence/commit/12b50d3e9238456b9bf965ae9777ed54a43c22c4). This combines the reproduction receipt and the last JSON line of formal.log. It retains source hashes for the verification files and runner. The export hash identifies this run, with no assumption that export order is portable.

Read the **formal** and **gate** fields. The template uses INFRASTRUCTURE_ONLY for an empty experiment suite, independently of the formal verdict. There are no empirical experiments.

- 29 infrastructure tests passed.
- 65 upstream and 10 local [axiom reports](../verification/axioms.json) matched exactly. All five local specializations use propext, Classical.choice and Quot.sound. No additional axiom was permitted.
- Peng's ExportRoots enumerated 1,237 safe project declarations. Lean and Nanoda accepted the same 3,553 declarations including dependencies and the ten local scope checks.

Run `python3 scripts/reproduce.py --formal --output ../TLCA-18-replay` in a clean checkout, choosing a new output path. Requires GitHub access, Git, Python 3.11+ and Lean 4.36.0 with its bundled checker tools. No mathlib or separate Nanoda installation.
