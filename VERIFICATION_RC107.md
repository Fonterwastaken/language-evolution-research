# RC107 — observed formal verification (16 December 2026)

**200 audited declarations** (192 main project + 8 RC101), 19 main modules, at exact commit `21c3d3c2296f6346b1e50d7435c3866ec59a3b61bf90caa67ab122914bd2bc40`. This is 45 new audited declarations relative to RC106. All six new modules compiled; the source coverage gate and dependency audit passed. Only permitted standard Lean axioms were reported, not proof escapes. Earlier candidate runs failed and were corrected; they do not establish certification.

| Workflow at exact code commit 21c3d3c... | Run | Observed result |
|---|---|---|
| Lean build and axiom audit | [49687040083](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49687040083) | success |
| Exact regression RC96–RC106 | [49687039781](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49687039781) | success |
| Pinned RC100 raw replay | [49687039845](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49687039845) | success |
| External UD diagnostic | [49687039865](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49687039865) | success |
| External CommitmentBank diagnostic | [49687039882](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49687039882) | success |

Artifact 16949670555, `verification/RC107/lean_audit.zip`; SHA256 `7f629c581be9e12a33c586d3de9a677c6a4ec0ef0750d44e5bdf854b3283c60e`. The certificate applies to the actual Lean source at that commit. Documentation and archive-only updates made afterward are not an additional observed CI run.

`Formal/Robustness.lean`, `Formal/Horizon.lean`, `Formal/Catalogue.lean`, `Formal/Stationary.lean`, `Formal/Architecture.lean` and `Formal/Spectral.lean` are the new modules. The exact scope of their statements and remaining model-level obligations is in `rc107/FORMAL_CLOSURE.md`; priority review and release limitations in `rc107/PRIORITY_RC107.md`. The 200 figure is a count of audited declarations, not a proof of 100% manuscript coverage, external review, global novelty, or human learning. The pinned corpus workflows replay the earlier diagnostics; no new human data were collected.
