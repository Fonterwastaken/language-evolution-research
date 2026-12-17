# Language evolution research — RC100 / RC101

Konrad Spyrka. AI-assisted research drafts, not peer-reviewed. The three manuscripts are conditional mathematical models, not a proven general theory of language evolution. No prospective human experimental results are claimed.

## Manuscripts

- [Paper 01](PAPER_01.md) — matched predictive experiments and semantic identification.
- [Paper 02](PAPER_02.md) — matched exposure and transient transmission of meaning.
- [Paper 03](PAPER_03.md) — adaptive lexical inventories and a cost transition.
- [RC101 finite bridge](rc101/RESEARCH_RC101.md) — task-optimal observation channels, their identification and posterior-sampling recovery rates, and a counterexample to general scalar ordering.

## Reproduction and verification

- [RC100 empirical report](EMPIRICAL_RC100.md), [results](RC100_results.json), [source hashes](SOURCE_HASHES.tsv). [Raw data CI](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49664246095) successfully replayed the three pinned source blobs at commit `f09cbb1e83be0bccc1f566da40e7e414ca333b0ff36f2bf0e07c728ef0688af9`.
- [RC99/RC101 exact checks](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49664246202) passed at the same commit. These are finite synthetic checks, not human evidence or general proof certificates.
- [Lean verification](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49665246311): **54/54 declarations compiled and passed axiom audit** at commit `669321c00b0839718e2534bd16f3b5bc2f84d445c20c187629a3602f1f1dde67`. See [verification record](VERIFICATION_RC101.md). Lean/mathlib v4.19.0 and nine dependency revisions are pinned. [Coverage ledger](RC98_COVERAGE.md) lists the manuscript-level gaps. A green build of candidate lemmas would not constitute full manuscript formalization.
- [Proof supplements](MATHEMATICS_RC96.md), [RC97](MATHEMATICS_RC97.md), [RC99 audit](RC99_PROOF_AUDIT.md), [priority ledger](PRIORITY_RC99.md), [publication gate](PUBLICATION_GATE.md), [handoff](HANDOFF.md).

The original RC100 source and RC101 overlay are preserved in this merged working package, with old workflow/README/handoff/hash files stored under `historical/rc100/`. Active workflows use an exact SHA-1/SHA-256 checkout, run raw replay, exact regression checks and Lean separately. Historical nested checkpoint ZIPs are **not** redistributed publicly; see [archive provenance](HISTORICAL_ARCHIVES.tsv). No third-party raw corpus is included. No license for original materials is assigned without author approval.

## RC102

New work: [model-level derivations and counterexample](rc102/RESEARCH_RC102.md), [exact regression](rc102/verify.py), [experimental design](rc102/EXPERIMENT_RC102.md), `Formal/Channel.lean`, and `Formal/Semantic.lean`. RC101's 54-declaration certificate remains valid at its recorded commit; inspect current CI for new candidate declarations. The project is still a theoretical research draft, not peer-reviewed or a validated theory of language origins.

**Observed RC102 CI:** 104/104 Lean declarations compiled and passed axiom audit, exact regression, pinned raw replay and fresh grouped refits all passed at the commit in [VERIFICATION_RC102.md](VERIFICATION_RC102.md). [Empirical sensitivity results](rc102/EMPIRICAL_RETRAIN.md). The full normalized four-scene phase is now encoded, not the general linguistic theory.

## RC103 — current review checkpoint

Start with [reviewer entry point](REVIEW_START_HERE.md), [English technical brief](rc103/REVIEW_BRIEF_EN.md), and [Polish semantic examples](rc103/SEMANTIC_REVIEW_PL.md). [RC103 research](rc103/RESEARCH_RC103.md) adds categorical retention, a nested-entailment obstruction and exact posterior-category reconstruction. [External UD diagnostics](rc103/EMPIRICAL_EXTERNAL.md) report both positive and negative results. **123 declarations compiled and audited; all four triggered RC103 code workflows green** ([record](VERIFICATION_RC103.md)). Historical statuses above are preserved for provenance; the current manuscript-level gaps are in RC98_COVERAGE.md. Review drafts, not final submissions.

## RC104 — targeted review closure

[New proof supplement](rc104/RESEARCH_RC104.md), [review decision and priority boundaries](rc104/REVIEW_DECISION.md), [exact checks](rc104/verify.py), [results](rc104/results.json), and `Formal/ReviewClosure.lean`. Scope: multi-trial truth-label testing, hidden class vs known dependence, and bounded-loss perturbations. This is a review checkpoint, not a peer-reviewed discovery announcement. Current compiler status is separate from prose proof and prior certificates.

**Observed RC104 CI:** [137/137 declarations, all five workflows passed](VERIFICATION_RC104.md). Start with the [self-contained joint theorem](rc104/JOINT_THEOREM_REVIEW.md) or [review entry point](REVIEW_START_HERE.md). [External CommitmentBank diagnostic](rc104/EMPIRICAL_COMMITMENTBANK.md) is exploratory and complete-case only.

## RC105 — sharp posterior-coupling envelope

[New derivations and priority audit](rc105/RESEARCH_RC105.md). Independent exact enumeration establishes the 1/12 gap as maximal within the normalized four-scene balanced-label low-fee model. The two-label common-channel feasibility interval and sharp BSC score envelope extend Papers 01–02. New Lean candidate `Formal/Coupling.lean`; see CI before claiming certification.

[Entailment extension](rc105/ENTAILMENT_RC105.md): matched known-label experiments and equal one-trial MAP can still produce different multi-trial learning and posterior recovery.

[Unequal-exposure extension](rc105/UNEQUAL_EXPOSURE_RC105.md): exact containment interval and operator diameter for arbitrary matched singleton frequencies under a fixed budget.

## RC106 — adversarial assumption audit

[Robustness and counterexamples](rc106/ROBUSTNESS_RC106.md) prove the A/B Blackwell ordering under arbitrary interior meaning priors and symmetric label noise, exact noisy acquisition bounds, generalized spectral formulas, failure of informative mask / independent-error shortcuts, and exact architecture margins. [Exact tests](rc106/robustness.py), [results](rc106/results.json): 4,145 synthetic assertions. No independent human review or claim of global priority.

**Observed RC105–106 CI:** [155 audited declarations, five workflows passed](VERIFICATION_RC106.md) at the certified code commit. The separate complete [Blackwell catalogue](rc106/BLACKWELL_CATALOGUE.md) has passed the exact regression as well. No claim of full manuscript formalization or independent priority.

## RC107 — model-level formal closure checkpoint

Start with [claim-level coverage](rc107/FORMAL_CLOSURE.md), [exact compiler evidence](VERIFICATION_RC107.md) and [priority and release boundaries](rc107/PRIORITY_RC107.md). Full certification of the encoded library is distinct from full mechanization of the three manuscripts. The narrow finite joint theorem is the review target; broader theory, external review, global priority and human evidence remain separate.

## RC108 research extension

- [New exact TV–decision-regret frontier, structural obstruction and product amplification](rc108/THEOREMS_RC108.md)
- [Claim-level formal scope and residual obligations](rc108/FORMAL_SCOPE_RC108.md)
- Exact rational tests: `python3 rc108/exact_frontier.py`; independent numerical LP: `python3 rc108/frontier.py` (requires NumPy/SciPy); independent-copy likelihood calculation: `python3 rc108/amplification.py`.
- RC108 compiler status must be tied to the exact GitHub Actions run. No claim of independent specialist review, human validation, or world priority.

## RC109 additions

[New theory and independent exact tests](rc109/THEOREMS_RC109.md): fixed-inventory information frontier, exact discontinuity, universal cut storage threshold, general correlated-noise syndrome spectrum. See the exact workflow result and coverage ledger before treating candidate formal statements as certified. The unrestricted RC108 frontier is not generally attained by constrained dictionaries. No new participant data, independent review or priority clearance.

## RC174 — frozen formal library complete
[Final certificate](rc174/FINAL_LEAN_CERTIFICATE.md): 449/449 main declarations and 8/8 RC101 bridges, full aggregate Lean build and axiom audit at RC172. This is the current formal status; preceding checkpoint figures are historical. The three manuscripts are still research drafts, with analytical scope and independent review gates distinct from the verified library.

## RC175–176 — independent review package
[Claim scope](rc175/CLAIM_SCOPE.md), [three short mathematical review targets](rc175/REVIEW_BRIEFS.md), [one-page Polish research question](rc175/PROBLEM_GAP_SOLUTION_PL.md), and [bounded literature comparison](rc176/PRIORITY_COMPARISON.md). The 449+8 certificate is unchanged. No external review or preprint submission has been completed.

## RC179 — response to external criticism
[Mathematical corrections and counterexamples](rc179/RESPONSE_AND_PROOFS.md), [accessible Polish four-scene note](rc179/REVIEW_NOTE_PL.md), [two experiment designs](rc179/EXPERIMENTS.md). The 449+8 Lean library is unchanged. This checkpoint does not claim that linguistic universals are explained or that the reviewers endorse the work.

[RC180: object-level observation noise robustness](rc180/NATURAL_NOISE.md), exact finite models; original formal library unchanged.

## RC181 — nondegenerate information selection
[New conditional theorems, counterexamples and exact identity-leak boundaries](rc181/THEOREMS.md); [Polish review note](rc181/REVIEW_NOTE_PL.md); [falsification protocol](rc181/FALSIFICATION_PROTOCOL.md). No independent review, empirical validation or new Lean certificate claimed.

[RC182 — outside-restrictor exact separation and intermediate classification](rc182/OUTSIDE_RESTRICTOR.md).

[RC183 — distribution-free impossibility boundary](rc183/NO_GO.md). Same exposure and per-scene accuracy can support any balanced optimum; the empirical channel assumptions are indispensable.

[One-page Polish note for external criticism](rc183/ONE_PAGE_PL.md). The note is accessible and explicitly does not claim that the historical problem is solved.

## RC185 — binomial observation channel and publication gate
[General high-noise theorem, exact two-student phase and low-noise obstruction](rc185/BINOMIAL_CHANNEL.md); [release gate and literature comparison](rc185/RELEASE_GATE.md). The frozen Lean library is unchanged. Breakthrough announcement remains blocked pending external review and, for linguistic claims, empirical testing.

## RC186 — exact finite count-noise classification
[Three/four-student phases, complete proof and formal scope](rc186/PHASES.md). 13 new Lean candidates require separate compiler evidence; the earlier certificate is unchanged.

## RC187 — direct probability verification
[Physical polynomial audit, endpoints and independent review checklist](rc187/PHYSICAL_AUDIT.md). 15,352 coefficient equalities, no discrepancies. The 462 main-declaration target is unchanged; the last confirmed full certificate remains 449+8.

## RC189 — expanded frozen certificate and concrete pilot
[462+8 formal certificate](rc189/FINAL_CERTIFICATE.md) · [matched-exposure paradigm pilot](rc189/PARADIGM_PILOT.md). No external review or participant data.

## RC190 — acquisition without nominated rules
[Full hypothesis identifiability, exact predictions and scope](rc190/ACQUISITION.md) · [one-page discussion with Sonia](rc190/SONIA_DISCUSSION.md). New analytic results and exact computational replay, not human data or additional Lean certification.

## RC191 — full-class acquisition formal candidate
[Scope and replay status](rc191/FORMAL_SCOPE.md). 14 additional candidates, not yet certified.

## RC192 — robustness to actual acquisition design
[Symmetry theorem, positive-only and balanced blocks, exact count imbalance](rc192/DESIGN_ROBUSTNESS.md). New analytic/finite computation; no additional Lean changes or behavioral evidence.

## RC193–194 — frozen certificate and exact quota design
[476+8 certificate](rc193/FINAL_CERTIFICATE.md) · [quota-controlled acquisition experiment](rc194/QUOTA_EXPERIMENT.md). No new human data or independent endorsement.

## RC195 — stimulus protocol QA
[Generator, exact packet-symmetry proof and pilot gate](rc195/PILOT_QA.md). No participant-facing deployment or recruitment.

## RC196–197 — statistical QA and release ledger
[Analysis candidate and exact synthetic tests](rc196/ANALYSIS_PLAN.md) · [final gate ledger](rc197/RELEASE_LEDGER.md). No new human data or external review; formal scope frozen.

## RC198 — local QA demonstrator and review scope
[Local-only demo and CI test](rc198/DEMONSTRATOR.md); updated scope in each consolidated manuscript. No participant study or submission.

## RC200 — start here for independent review
[Polish overview and three standalone mathematical notes](rc200/START_HERE_PL.md) · [one-page discussion with Sonia](rc200/SONIA_ONE_PAGE.md). Exact four-scene frontier table and replay; no new Lean declarations or human data.
