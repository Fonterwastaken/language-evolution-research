# RC185 — release gate and literature audit (16 December 2026)

## Exact release scope

The original three manuscripts remain separate conditional mathematical contributions. RC179–185 is an analytical follow-up on the linguistic objection, not evidence that the origin of semantic universals has been solved. The prior 449+8 Lean certificate is immutable and does not cover these extensions.

| Gate | Evidence / status |
|---|---|
| Original frozen library | 449 main + 8 bridges; aggregate Lean and axiom audit RC181 run 49921384362 successful. No subsequent Lean changes. |
| RC179–184 numerical reproduction | Latest complete exact-replay run 49922522668 successful. |
| RC185 natural-noise robustness | New analytical proofs plus exact integer replay of 27320 scores; separate CI required. |
| Statement/proof scope | The original mapping RC175 and this scope addendum identify conditional claims, analytical rather than Lean status, and counterexamples. |
| Novelty | Bounded source-level comparison below; no exhaustive proof-level priority determination. |
| Independent review | No independent positive proof review for all three main claims or new extensions. Szymanik's substantive objections addressed in a revised note, not externally accepted. |
| Human acquisition / lexical selection | No participant data on the proposed manipulation. Existing experimental and corpus evidence cannot identify the proposed selection pressure. |
| Preprint | Draft material available; venue-specific formatting, author accountability and submission not completed. |
| Breakthrough announcement | BLOCKED. The mathematical claims may be circulated for critique with explicit assumptions; neither a general solution of semantic universals nor confirmed novelty follows. |

## Direct precedents and non-overclaims

1. Carcassi, Steinert-Threlkeld & Szymanik 2021, https://doi.org/10.1111/cogs.13027, already model emergence of monotonicity by neural iterated learning. Their monotonicity analysis assumes conservativity and universe independence; the study also addresses quantity. Our result is not a replication or a replacement. It compares specific noise channels and an explicit prediction-gain objective, not the same learner.
2. Chemla, Buccola & Dautriche 2019, https://doi.org/10.1093/jos/ffz001, already connect semantic connectedness and learning. The path boundary minimization is elementary and closely related. Do not claim the discovery of a connectedness principle.
3. Steinert-Threlkeld 2021, https://doi.org/10.3390/e23101335, explicitly develops information-theoretic degrees of universals and tests efficient communication in quantifier languages; the reported random-sample degrees do not correlate with optimality. Our objective predicts a binary label from a stipulated observation, not the same whole-language complexity/informativeness tradeoff. This distinction is crucial: a single best predicate is not a lexicon model.
4. Van de Pol et al., Quantifiers satisfying semantic universals have shorter minimal description length, https://www.sciencedirect.com/science/article/pii/S001002772200138X, supply another competing explanation. Compare held-out predictions of description length and noise-selection, not just qualitative direction.
5. Pauw & Hilferty 2012, https://www.benjamins.com/catalog/ais.3.14pau, already propose cultural-evolution mechanisms for quantifiers driven by environmental constraints. Perfors & Navarro 2014, https://doi.org/10.1111/cogs.12102, show environmental structure can influence language evolution. Neither general environmental explanation is novel here.
6. Ramotowska, van Maanen & Szymanik 2026, https://doi.org/10.1016/j.cognition.2026.106523, report actual between-subject quantifier acquisition evidence for conservativity, quantity and upward monotonicity. The dataset is listed at https://osf.io/gv25w. It does not randomize the noise-channel or the Brier selection mechanism of RC185; no fresh raw-data analysis in this iteration. A new controlled experiment remains necessary to identify those causal effects.
7. Sarafoglou et al. 2026, https://doi.org/10.1007/s42113-026-00302-x, separate meaning thresholds, vagueness and response noise in hierarchical modeling. Their finding that absolute semantic representations can change while relative order remains stable reinforces the need for calibrated measurement rather than interpreting all errors as perceptual noise.
8. Standard Boolean noise stability/Walsh methods and Courtade-Kumar's most-informative-Boolean-function question (https://ieeexplore.ieee.org/document/6620221/) are close mathematical background. The RC181 full-vector dictator proof uses a quadratic score, not a claim about the full mutual-information problem. Majority and low-influence theorems are not discoveries of this project. The explicit finite count-only comparison is a candidate conditional contribution; equivalence to known results remains a reviewer question.

## Falsification priority

Pilot must estimate count priors, the joint confusion matrix, and individual response/semantic noise separately. Test the competing uniform path versus binomial individual-noise model (especially the opposite prediction at low noise for even sizes). For the two-student case preregister the exact ideal Brier transition at rho^2=2/3 and compare to no-informativeness-reward control. Do not claim that human discontinuities must match the ideal threshold. Keep acquisition of assigned labels separate from free lexical choice. Use unseen identities and outside-restrictor edits; model uncertainty and test cross-size transfer. Human approval, consent and independent methods advice are outstanding.

## Publication decision

Circulate short, concrete mathematical claims with assumptions and links, not a press release. Do not continue adding declarations merely to improve a progress number. Before announcing a new mathematical discovery, obtain proof-level criticism, a priority determination against the nearest theorems, and verify any claimed formalization. Before announcing a general linguistic explanation, additionally obtain independent human data and evidence against competing explanations. These are non-interchangeable gates.


RC186 adds exact d=3,4 phases and 13 new Lean candidates, separate from the previous 449+8 certificate. See [proof and scope](../rc186/PHASES.md). No independent review or human evidence.

RC187: all five RC185 workflows passed. Direct physical polynomial check RC187 passed locally in exact integer arithmetic. RC186's 13 Lean candidates remain awaiting compiler verification; no expansion of their scope. [Review boundary](../rc187/PHYSICAL_AUDIT.md).

RC188: 449+8 certified, 13 new candidates. All reported RC186 compiler defects repaired without changing the intended claims; a new aggregate build is necessary. See [repair ledger](../rc188/COMPILER_REPAIR.md).

RC189: **462/462 +8 certified**; [certificate and scope](../rc189/FINAL_CERTIFICATE.md). All five RC188 workflows succeeded. External proof review and empirical gates remain open.

RC190: full hypothesis identifiability and exact acquisition benchmark, separate from the frozen 462+8 certificate. [Review packet](../rc190/SONIA_DISCUSSION.md). No participant data, independent review, or announcement.

RC193 certifies the expanded 476+8 scope. RC194 adds the fixed-count quota protocol, exact replay and candidate methods design; no new Lean declarations. External review, priority and empirical gates open. [Details](../rc194/QUOTA_EXPERIMENT.md).

RC195 synthetic stimulus packet QA passed. [Pilot gate](../rc195/PILOT_QA.md). Real pilot and confirmation remain open, as do specialist review and priority. The 476+8 Lean certificate is unchanged.

[RC197 release ledger](../rc197/RELEASE_LEDGER.md) supersedes older gate counts and identifies the completed 476+8 certificate and remaining external and empirical gates. No breakthrough announcement.
