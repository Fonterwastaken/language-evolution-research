# RC101 — observed GitHub verification

15 December 2026. **54/54 candidate declarations compiled and passed the kernel axiom audit**, covering 46 RC98 statements and 8 RC101 statements. This is not a certificate of all manuscript-level claims or scientific novelty.

Verified commit: `669321c00b0839718e2534bd16f3b5bc2f84d445c20c187629a3602f1f1dde67`.

| Check | Outcome | Evidence |
|---|---|---|
| Lean build and axiom audit | Passed | [Run 49665246311](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49665246311) |
| Complete source SHA-256 manifest and exact regressions | Passed | [Run 49665246487](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49665246487) |
| RC100 pinned raw-data replay and fixtures | Passed | [Run 49665246294](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49665246294) |

The three jobs checked out the exact commit. The Lean artifact `16938996120` (SHA-256 `10fb63c3a1f7ed61c3b357a87d6b9ffc4bf6cd5a701e4c15ca6c4bc5d78b6e06`) contains the compiler output, axiom reports, checked-out commit and generated Lake manifest. Its actual files are archived under `verification/RC101/`; the generated `lake-manifest.json` is now pinned in the repository. The audit allows only `propext`, `Classical.choice`, and `Quot.sound` and rejects `sorryAx`, explicit proof escapes and missing declarations.

The initial failures were SHA-1/SHA-256 checkout incompatibility, absent Lake manifest, and an elaboration error in `RC98.stationary_MAP_threshold`. The final proof fix introduces an explicitly typed intermediate equivalence; the theorem statement is unchanged.

Remaining: the manuscript-level gaps in RC98_COVERAGE.md (including full decision-tree phase theorem, finite-field/spectral arguments, channel-level and garbling derivations, and stationary existence/uniqueness). Independent priority review, external evaluation and prospective empirical tests are not supplied by Lean. The local and CI checks are evidence of reproducibility under the stated models, not generalization.
