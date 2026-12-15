# RC104 observed verification record

16 December 2026. Code commit `7dc6c0c77c5bd43ee1d268a6bac02741a55a719b190cb3f3bc77bbec61619674` (advanced to main). All five triggered workflows completed successfully at this commit.

| Workflow | Observed result |
|---|---|
| [Lean verification](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49677548270) | success; job 153017861905; 129 project + 8 RC101 declarations audited = 137 |
| [Exact regression and manifest](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49677548220) | success; includes 5,359 new exact RC104 checks |
| [Pinned raw replay](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49677548268) | success |
| [External UD diagnostic](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49677548284) | success |
| [External CommitmentBank diagnostic](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49677548251) | success |

Actual archived compiler and axiom logs, checkout commit and toolchain manifest: `verification/RC104/lean_audit.zip` (artifact 16944422155, SHA256 `42665671c6911ff89b6d61ab27793012a8e263ee8621077ca83489eae379545e`). The initial candidate build had technical elaboration/syntax errors in zero-product and absolute-value proofs; fixed before the successful build, not bypassed. Audit permits only standard Lean axioms propext, Classical.choice and Quot.sound; no sorryAx. The 14 new declarations in Formal/ReviewClosure.lean cover finite garbling risk, exclusive support overlap and full-labelled product risk, latent-class likelihood/posterior and recovery, bounded expectation and strict-gap stability. The mathematical prose contains additional derivations not fully mechanized; consult RC98_COVERAGE.md. The prior 123-declaration RC103 certificate remains historical.

Actual aggregate CommitmentBank artifact `verification/RC104/commitmentbank_metrics.zip` (artifact 16943283228, SHA256 `2e3925814ec49c40ee664a60d932e906dadbc118a10be62d4e0a06a49f81a92e`) came from [successful run 49677440691](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49677440691), before the Lean-only fix. The corpus diagnostic reran successfully at the certified code commit. See rc104/EMPIRICAL_COMMITMENTBANK.md for complete-case selection, held-out verbs, limitations and negative transfer result. This is not a direct replication of Polish NLI or acquisition evidence. No third-party corpus text is archived.

A subsequent documentation/archive commit adds this record, updated review notes and observed aggregate results without changing the verified Lean or Python sources. Its own CI status is separate from the observed code certificate. No independent review, priority clearance, venue acceptance or human acquisition experiment is certified.
