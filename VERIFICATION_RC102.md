# RC102 observed verification — 15 December 2026

Exact tested commit `1ae6f3efdb09621589faf0076ad14882cf7cbbb61328de174b45a23e6200f52c`, advanced to `main` after four successful jobs. A later evidence-only commit is not itself the tested commit. Lean 4.19.0, mathlib and dependency revisions pinned by lake-manifest.json.

| Workflow | Observed outcome | Run |
|---|---|---|
| Lean build and axiom audit | 96 + 8 = 104 declarations, success | [49672074684](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49672074684) |
| Exact regression | Success | [49672074731](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49672074731) |
| Pinned RC100 raw replay | Success | [49672074721](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49672074721) |
| Pinned source retraining | Success | [49672074812](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49672074812) |

Archived actual CI artifacts: `verification/RC102/lean_audit.zip` and `verification/RC102/retraining_metrics.zip`. The former includes the checked-out commit, pinned dependency manifest, compiler log, and axiom output. The latter includes aggregate retraining metrics only.

- `verification/RC102/lean_audit.zip` SHA-256 `5f662959814a0ad003fa0995c77c1eb47093f2010e29f25d5794d697fd91121d`.
- `verification/RC102/retraining_metrics.zip` SHA-256 `103c666beb9b4512aa3ddc9c443f7ce509c90af094ba1b0bf062c8c163f96b19`.

## Scope

The full normalized bounded-depth four-scene model, its finite policy frontier, all-optima cost phase, explicit semantic witness trees, finite channel identities and contraction are now mechanically certified as stated. The general n scene-information gap has a manuscript proof and exhaustive synthetic checks for small n; it is not a full general tree theorem in Lean. Stationary existence has an explicit classical series proof in prose; the series is not formalized. Earlier P1 feasibility, P2 spectral/coding and P3 general continuous-price claims retain the remaining gaps in RC98_COVERAGE.md. The new data analysis tests robustness to training and grouping choices, not causal language acquisition, and no new participants or independent external dataset were collected. No priority claim, external peer review or acceptance is established.
