# RC97 critical review and publication gate

## Scope and status

Reopened RC96, verified 34/34 declared SHA256 entries, reran four RC96 scripts (42,065 exact assertions), preserved earlier recorded 7,576 exact assertions, and ran new 19,630 exact checks (P1 705 / P2 18,413 / P3 512). New total rerun/new RC96–97 61,695; including the recorded historical RC94–95 rerun, 69,271. No independent review or formal certification. The prior mathematical results remain under their original assumptions. RC97 supplies four extensions/corrections, not a resolution of all outstanding theoretical problems.

| Paper | New mathematical work | Limits | Gate |
|---|---|---|---|
| 01 | P1-97 exact pair Bayes error for arbitrary cue disagreement; strict monotonicity and multiway sufficient design bound | Classical testing/Hellinger; no general multiway exact result from pairwise geometry | External proof/priority review; new acquisition data |
| 02 | P2-97A general finite MAP threshold; P2-97B mismatch drift identity and exact counterexample without symmetry | Linear quotient/monotonicity not extended to arbitrary classes; prior/temperature assumptions matter | External proof review, theorem comparison, formal encoding, calibrated experimental evidence |
| 03 | P3-97 sharp price design threshold for four equal-mass scenes; geometry trade-off | Restricted decision model, no human lexical derivation; unequal scene probabilities not solved | Compare costly tests / quantization, independent review, experimental cost calibration |

## Priority and prior work

Griffiths & Kalish (2007), https://doi.org/10.1080/15326900701326576, already studied Bayesian iterated learning including noisy two-language MAP, Gibbs and EM connections. Kirby, Dowman & Griffiths (2007), https://doi.org/10.1073/pnas.0608222104, already used exponentiated posterior and derived powered-prior stationarity under special likelihood conditions. See https://linglib.io/docs/Studies/KirbyDowmanGriffiths2007.html for a formal exposition of those conditions. We do not claim these mechanisms as novel. P2-97's strongest candidate is the restricted exact sign/distortion criterion together with a matched exposure construction, not the algebraic identity in isolation. P1 uses classical Blackwell and testing machinery; the matched experiment partition constraints are the relevant candidate. P3 uses familiar finite decision-tree and Bayes-risk methods; the all-optima architecture phase under a specific reusable-predicate constraint and the sharp threshold design are the candidate. See AUDIT_RC96.md for earlier sources. Search is nonexhaustive; absence of an identical theorem in checked sources is not evidence of global priority.

## Explicit remaining blockers

1. Independent mathematician and linguist review of actual proof statements and assumptions, full bibliographic cross-check, and author verification/disclosure of AI assistance according to target venue policy.
2. Full formalization (not merely algebraic lemmas) and a successful Lean CI run; no repository creation operation in connected GitHub interface and no local git network access.
3. Run pinned empirical replay, export clustered individual predictions, validate on independent corpus and quantify uncertainty. Existing results do not favor a unique mechanism.
4. Prospective experiments require institutional oversight, ethical approval as applicable, participant consent, calibration, pilot, locked preregistration and actual observations. No results invented.
5. A unified endogenous mechanism linking optimized lexicon to observation channel and learning prior remains open. Do not frame the three papers as a proven general language-origin theory.
6. Public repository pack contains updated Markdown sources and runnable candidates, not a final journal submission; choose venue and license, review metadata and rights. Keep historical archives offline unless cleared for disclosure.

Recommendation: circulate Paper 02 as a narrowly scoped mathematical review draft first; do not label it a verified breakthrough. Paper 01 and Paper 03 can likewise be circulated as drafts, with negative results and limitations. A preprint can be theoretical without human data if the scope, correctness, priority and disclosure are appropriate; empirical claims require actual data.

## RC98 formalization update

46 candidate Lean theorem declarations; exact source coverage and 11,578 new rational checks passed. No compiler execution or CI result. The full claim ledger is in `RC98_COVERAGE.md`. Full mathematical formalization and green CI remain open P0 gates. No publication or empirical claims were upgraded.

## RC99
Internal adversarial proof and literature audit completed at the scope described in RC99_PROOF_AUDIT.md and PRIORITY_RC99.md. New exact checks: 4,781. Added explicit P1 higher-order geometry counterexample and narrowed claims/citations. External review (EXTERNAL_REVIEW_RC99.md), complete Lean and global priority remain open. No empirical status change.

## RC100
All three original Git blob identities and 30 full-corpus mask counts plus six NLI confusion matrices reproduced in the connector execution. New paired cluster bootstrap, NLI factivity ablation and largest-component deletion sensitivity completed. See EMPIRICAL_RC100.md. The conditional uncertainty gate is met for the original exploratory diagnostics, not the population/generalization gate. True external validation, full retraining uncertainty and human experiments remain outstanding; local real-data replay/CI is still unobserved. Paper 03 empirical status unchanged. RC98 and external review still open.

## RC101 repository integration
The repository now exists. At commit f09cbb1e83be0bccc1f566da40e7e414ca333b0ff36f2bf0e07c728ef0688af9, RC100 raw replay and RC99/RC101 exact checks passed in GitHub Actions. This resolves the original network-execution blocker for those exploratory results, not independent validation or human data. Lean install was successful but initial build failed for missing Lake manifest; the workflow now resolves dependencies before compilation. See live CI. RC101 derives a finite endogenous fee-to-transcript example only; no general language-origin theorem is asserted.

## Observed green Lean CI
54/54 encoded declarations compiled and passed axiom audit at the exact commit in VERIFICATION_RC101.md. The corresponding exact regression/manifest and raw-data workflows also passed. This closes compilation of the encoded candidate declarations, **not** full manuscript-level formalization, independent review, priority or empirical generalization.

## RC102 scope corrections and remaining gates

The state/meaning distinction is now explicit, and the general scene-information bound, matched-known-label witness, semantic reversal and finite MAP stationary-law construction have mathematical proofs and exact synthetic tests (`rc102/RESEARCH_RC102.md`). New Lean candidates are in `Formal/Channel.lean` and `Formal/Semantic.lean`; see the actual CI at their commit for compilation status. They do not certify every manuscript theorem, tree-level global optimality, the stationary series, or empirical inference. An independent priority review and prospective human experiments are still required for claims beyond the mathematical models. A preregistration draft and power sensitivity are in `rc102/EXPERIMENT_RC102.md`.

## Observed RC102 verification
All four workflows green at the exact commit in VERIFICATION_RC102.md. 104 declarations audited. The full normalized four-scene bounded-tree phase is mechanically verified; general n and continuous-price proofs remain unencoded. Fresh grouped model refits were performed on pinned source bytes; RC102/EMPIRICAL_RETRAIN.md records positive and negative findings (path `rc102/EMPIRICAL_RETRAIN.md`). This closes the specified training-sensitivity gate, not independent population inference or a human causal test. Theory claims must remain conditional; external priority and review are outstanding.

## RC103 current gate (supersedes historical operational blockers above)

Repository, formal CI, original raw replay and specified external morphology diagnostic completed. All four triggered RC103 workflows green; 123 declarations audited. Broad formalization, independent priority and author/reviewer proof verification are incomplete. Review can begin now with a restricted theorem/experimental question (REVIEW_START_HERE.md). Do not advertise a verified general theory, human learning effect, or acceptances from researchers. NLI independent semantic replication, actual learning of dependencies, human causal tests and venue/rights/ethics work remain open.

## RC104 review closure

The three scoped papers are ready to circulate for targeted critical review, not for announcements of verified worldwide breakthroughs. RC104 supplies exact multi-trial learning bounds, an opposite-overlap hierarchical model, and a finite robustness proof, alongside an explicit claim-level review checklist. No human experiments or new priority clearance. Existing mathematical and empirical evidence must be interpreted under stated assumptions; all authorship, rights, independent review and institutional-ethics gates remain. See [RC104](rc104/RESEARCH_RC104.md) and [review decision](rc104/REVIEW_DECISION.md).

Observed RC104 code certificate: 137 audited declarations, five successful CI workflows (VERIFICATION_RC104.md). The external CommitmentBank diagnostic adds English speaker-commitment evidence, not a direct replication of Polish NLI. Independent mathematical and linguistic review remains necessary; no ethics approval or prospective human results.

## RC105

Internal independent-method audit sharpens the two-label BSC case, and the finite joint witness is maximal within its normalized low-fee class. No new human data. Explicit priority boundaries in rc105/RESEARCH_RC105.md; the splitting lemma and Fréchet bounds are classical. External review and original broad formalization gates unchanged.

## RC106 adversarial review gate
New exact assumption tests and strengthened theorem proofs are in rc106/ROBUSTNESS_RC106.md. Matched task-optimal A/B Blackwell order and exact noisy-prior gap, informative mask and correlated error counterexamples, corrected spectral formulas, finite architecture margins. Internal mathematical checks only. Global priority, model-level formalization, independent proof review, ethics, calibrated participant study and actual human evidence remain separate open gates.

## RC106 observed gate
155 declarations audited and all five code workflows green at the commit in VERIFICATION_RC106.md. The all-480 Blackwell catalogue also passed exact CI; its complete classification uses rational garbling certificates, not human data. Recommend independent review of the precise constrained theorem and its assumption boundaries, not an announcement of a proven language-origin theory. The mathematical priority claim remains unconfirmed and author/reviewer verification, independent replication of learning mechanisms and participant ethics/calibration remain outstanding.

## RC107 release decision

The reviewable mathematical core is narrower than the three original manuscripts. Exact formal coverage and code certification are documented in rc107/FORMAL_CLOSURE.md and VERIFICATION_RC107.md. Specific recent and older prior art is recorded in rc107/PRIORITY_RC107.md. A narrowly scoped theoretical preprint may be prepared for external criticism after author verification, attribution/rights and venue policy checks; do not claim a fully mechanized general theory, global priority, peer review or empirical confirmation. General proofs, prospective human experiments and independent specialist criticism remain open. No new participant data, approval or license decision in this checkpoint.

## RC108 additional candidate theorem

The exact task/semantic TV frontier and price-bin obstruction are a potentially useful stand-alone theoretical extension, but the wider privacy–utility tradeoff literature is close. Compare Rassouli & Gündüz arXiv:1801.02505 / IEEE TIFS and the large-sample Blackwell/Rényi literature before asserting novelty. The unrestricted action channel is not the fixed-inventory architecture model; do not silently transfer attainment. No independent review or human evidence was obtained in RC108. Freeze exact assumptions and proof obligations, including full Lean integration, before a broad announcement.

## RC109 additional result and scope

The fixed-dictionary discontinuous frontier and universal logarithmic-vs-linear cut-budget distinction are now the candidate integrated mathematical contribution. The broader privacy–utility literature includes constrained mechanisms, active hypothesis testing, and nonspecific-task constraints; no priority clearance from abstract searches. Exact proof and rational regression plus Lean code are in rc109/ and Formal/ (see exact CI status). The finite-field spectrum uses classical character methods with a syndrome-conditioned posterior construction. A scoped preprint is a candidate for review after author verification, attribution and venue checks; no general language-origin breakthrough, new human evidence or independent endorsement. Complete general finite-field and measure-theoretic formalization still open.
