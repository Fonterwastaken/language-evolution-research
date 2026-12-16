# RC98 claim-level formalization ledger

Legend: **Candidate** = Lean statement and proof script written, compilation not performed. **Partial** = supporting candidate statements written, but the stated manuscript result has unencoded mathematical steps. **Open** = no model-level Lean formalization. Historical RC98 scope statuses are retained. RC101 subsequently compiled and audited all 46 RC98 declarations and 8 RC101 declarations at the commit in VERIFICATION_RC101.md. The individual encoded statements are certified; the table still accurately records incomplete manuscript-level coverage.

| Manuscript result | Status | Encoded content and remaining gap |
|---|---|---|
| P1 T1 independent-label sharp feasibility | Partial | Finite absolute-mean bound; majority expectation, necessity, attainment, Blackwell equivalence open. |
| P1 T2 dependent-label sign feasibility | Open | Covariance range, pseudoinverse construction, mutual garbling equality case. |
| P1 Prop 3 fixed-signal LP | Open | Coupling variables and both directions. |
| P1 Prop 4 one-block dual | Open | Convex separation, attainment, balanced-pair formula. |
| P1 finite-sample error (RC95/97) | Partial | Bayes risk, four-outcome one trial, recursively collapsed mixture, lower/upper/monotonic bounds; arbitrary product likelihood reduction and binomial identity open. |
| P1 Prop 5 finite-field Bayes factor | Open | Fibers, ranks, convolution and likelihood comparison. |
| P1 RC96 B1 multiway law | Open | Exact randomized tie calculation over competing blocks. |
| P1 RC96 B2 asymptotic threshold | Open | Large deviations, independent binomial competitors and limiting regimes. |
| P2 Lemma 1 Walsh spectrum | Open | Independent finite-product kernel and complete basis. Prior invariance encoded separately. |
| P2 T2/T3 operator diameters | Open | Sharp marginal bounds, schedule constructions, operator norms. |
| P2 T4 paired-schedule TV | Open | Fourier expansion, coefficient inequality, sharpness. |
| P2 T5 four-meaning TV | Open | Matching reduction and convex diameter. |
| P2 T6 row-space transfer | Open | Finite-field character orthogonality and convolution. |
| P2 RC95 heat-bath correspondence | Partial | General finite posterior-sampling invariant law; heat-bath operator correspondence and spectral comparison open. |
| P2 RC96 A1 quotient transition | Open | Coset counting, uniform fibers, tie probabilities and lumpability. |
| P2 RC96 A2 stationary resolvent | Open | Unique stationary distribution, inverse/series, quotient normalization. |
| P2 RC96 A3 covering-radius threshold | Partial | General conditional finite MAP threshold encoded; covering-radius identity open. |
| P2 RC96 A4/A5 monotonicity | Open | Nonnegative matrix series and reset mixing. |
| P2 RC96 D1 powered quotient | Open | Coset likelihood sum and beta-limit. |
| P2 RC96 D2 matched-mask sign reversal | Partial | Orbit stationary sign and gap, weighted drift; parity likelihood and beta monotonicity open. |
| P2 RC96 D3 symmetric channels | Partial | Orbit sign, strict positivity of weighted drift; involution decomposition, power monotonicity, and combination into full theorem open. |
| P2 RC97 A general MAP threshold | Candidate/partial | Finite channel, support and exact threshold conditional on existence of stationary law and attained maxima; uniqueness and existence open. Flow inequality conditional on aggregate balance. |
| P2 RC97 B effective distortion | Candidate/partial | Single-orbit sign, exact rational asymmetric counterexample; denominator positivity and aggregate channel modeling still open. |
| P3 T1 phase/all optima | Open | Full finite decision-tree and inventory proof, cuts, strict refinement, existence. |
| P3 T2 one-read separation | Partial | Scalar optimization of two gap bounds; actual inversion and missing-cut construction open. |
| P3 T3 quantitative separation | Partial | High-fee scalar gap; low-fee envelope concavity and actual truncation proof open. |
| P3 perturbation robustness | Open | TV/coupling and uniform policy cost comparison. |
| P3 four-scene exact optimum | Open | All injective/noninjective inventory reduction. |
| P3 RC96 C1/C2 all-price coexistence | Partial | Strict fee and paid-read inequality from boundary/truncation assumptions; policy existence, continuity, attainment, measure theory open. |
| P3 RC96 C3 atomless example | Open | Explicit continuous tent integration. |
| P3 RC97 harmonic design | Partial | Finite weighted integrated upper bound and midpoint crossing, geometric bound; tent definition, phase reduction and price-law supremum open. |
| COMBO RC96 E1 posterior bridge | Partial | Pointwise and weighted moment bounds, exact recurrence; tower identity and block symmetry of the original model open. |

## Next priority (after first real CI)

1. Fix compilation using logs rather than inventing successful results. Audit exact formal statements and dependencies. A green build for these 46 declarations is NOT full formalization of the three manuscripts.
2. Close P2 RC97 A and D3 end-to-end: finite stationary existence/uniqueness; full orbit stochasticity, positivity and beta sign; then D2 matched masks. These are the strongest candidate contributions and highest publication priority.
3. Close P1 finite product likelihood, exact binomial law and Blackwell matching construction, then feasibility theorem and finite-field arguments.
4. Close P3 exact finite decision-tree model, matching reduction, then continuous-price policy selection and existence.
5. Close remaining original spectral, TV, coding and perturbation results. Independent expert review and empirical testing are distinct publication gates.

## RC102 additions (candidate until compiler evidence)

- RC97A: explicit stationary law and uniqueness/contraction proof in RC102 §4; finite contraction/minorization and conditional uniqueness in Lean, stationary series still not formalized.
- COMBO: finite Bayesian posterior normalization, stochastic kernel, detailed balance, bilinear identity, garbling and labelled lift formalization candidates.
- RC101: derived exact likelihood counts and matched known-label posterior distributions in Lean; the full adaptive tree optimality remains a manuscript proof and exact Python enumeration.
- All other rows retain their open model-level gaps.

RC102 additionally supplies a full finite four-scene bounded-tree candidate (Formal/FourScene.lean), with explicit legal-tree enumeration, optimum and all-optima architecture phase for arbitrary real fees and semantic witness linkage. General n/continuous-price tree theorem remains open in Lean.

## Observed RC102 certificate
104 declarations compiled and audited at the exact commit in VERIFICATION_RC102.md. The new finite channel and labelled-lift identities, exact semantic tree witnesses, and normalized four-scene bounded-depth optimum/all-optima phase are now verified, replacing their candidate status above. This does not close general n/continuous-price tree formalization, full earlier spectral/coding/feasibility results, or the stationary series construction.

## RC103 observed coverage

123 declarations compiled and audited (115 project + 8 RC101); see VERIFICATION_RC103.md. New: categorical conditional mean, explained variance, normalized one-step retention and overlap/threshold identities; binary shared/difference coefficients; nested truthful-label TV and equal-base-rate obstruction; generic posterior-category inverse. The full binary multi-step spectral decomposition has written proof and independent exact tests, not one fully mechanized theorem. Explicit A/B witness Blackwell equivalence is reconstructed by exact rational Python; the generic inverse is in Lean. Original full P1 sharp feasibility/covariance/LP and asymptotic coding, P2 general Walsh/TV/finite-field and stationary series, P3 arbitrary-n/continuous-price tree and perturbation remain incomplete. Review scope and boundaries: REVIEW_START_HERE.md.

## RC104 model-level additions (compiler gate separate)

P1: exact finite product likelihood overlap for full deterministic truth-labelled scenes and common garbling risk inequality; repeated garbling extremes and continuous interpolation have prose proof. General partition feasibility/covariance and finite-field proof gaps remain. P2: explicit hidden-class likelihood/posterior and transition for dependent forms, known vs unknown dependency contrast; not a full arbitrary Walsh basis/coding formalization. P3: finite TV uniform-loss continuity and strict-gap transfer encoded; general policy-class and continuous price-law proof remain analytical. New declarations are candidates until observed Lean CI.

## RC104 observed compiler record
137 declarations audited, 129 project + 8 RC101; see VERIFICATION_RC104.md. The RC104 encoded finite results above passed. The unmechanized general results and priority, independent review and empirical gates remain open.

## RC105

Two-label posterior coupling is reduced exactly to Fréchet bounds and a finite transportation LP; BSC interval and score envelope are proved in rc105/RESEARCH_RC105.md. Formal/Coupling.lean encodes joint mass feasibility and interval/column identities plus BSC algebra. General N dependent-label feasibility and full Walsh/coding proofs remain incomplete. The 1/12 extremality check covers all low-fee normalized four-scene policies and balanced pairs; an additional candidate `Formal/Extremality.lean` links the finite optimum to a seven-partition catalogue and the exact matched-label bound. Check CI before certification.

## RC106 assumption extensions
Written proofs and 4,145 exact checks for A/B arbitrary prior/noisy truth labels, arbitrary deterministic noisy acquisition, biased independent features, correlated sign noise, informative mask counterexample, joint-law/approximate learner stability, and architecture margins. These particular extensions are not yet fully mechanized.

## RC105–RC106 observed certificate
155 declarations compiled and audited, including the RC105 aggregate joint posterior feasibility and normalized optimal-partition catalogue and sharp matched balanced-label bound, with verified conversion from integer scores to the rational metrics. See VERIFICATION_RC106.md. The new general arbitrary-prior/noisy-label dominance and spectral extensions, arbitrary-marginal schedule and all-480 Blackwell classification remain prose proofs/exact verification; no entire-theory formal certification. Original unmechanized general N feasibility, broader coding and arbitrary-n continuous-price models still need review.

## RC107 claim-level update

The new [model-level coverage ledger](rc107/FORMAL_CLOSURE.md) supersedes the older status for specific finite noisy A/B, all-horizon overlap, canonical Blackwell catalogue, Doeblin stationary existence/uniqueness, character-action, single-orbit and normalized architecture-margin lemmas. Only statements in the audited code commit in VERIFICATION_RC107.md are certified. The full general feasibility/coding/quotient/continuous-price proofs, along with raw-channel integration beyond the precise statements, are still not all formalized. See the ledger for the explicit residual obligations; the number of declarations is not a percent-complete metric for the manuscripts.

## RC108 candidate update

The [RC108 formal ledger](rc108/FORMAL_SCOPE_RC108.md) tracks new arbitrary finite posterior LP, moment-range feasibility, labelled TV–regret and conditional full-information bound. The sharp finite and continuous frontier and product Chernoff separation are analytical proofs with exact tests; their complete model-level mechanization remains incomplete. Earlier RC107 residual obligations retain their status unless explicitly superseded by a verified declaration. A source gate or test result is not compiler evidence.

## RC109 progress (compiler gate separate)

- Fixed reusable dictionary with public tree-choice seed: general finite-price Minkowski sum and continuous-price compactness/duality, exact recursive Lagrangian; proof in `rc109/THEOREMS_RC109.md`. Exact weighted four-scene discontinuity; kernel candidate `Formal/InventoryFrontier.lean` certifies legal-tree bounds, four attaining policies and mixtures. `Formal/QueryInfo.lean` connects actual deterministic singleton label likelihoods, strict same-action split and public mixture TV. General all-meaning cut threshold has an analytical tree argument. Hidden seeds, full arbitrary dictionary closed-form frontier and continuous-price Lean proof remain separate.
- General syndrome-conditioned finite-field spectrum, including rank-deficient maps and correlated errors: analytic proof and 11,764 exact tests. `Formal/WalshBasis.lean` is the candidate actual Boolean-cube orthogonality/inversion/Parseval and real-character cancellation/syndrome square. Full finite-field row-space and posterior fiber bridge, convex-hull attainment for general fixed-budget marginals, and older powered-quotient results remain unmechanized. Standard finite multiway Chernoff and repeated bit sharp ranges are written proof additions, not new coding theory.
- Prior literature search identifies constrained release mechanisms (Wang, Basciftci, Ishwar 2017) and active privacy (Erdemir, Dragotti, Gündüz 2021); broad novelty unsupported. No external review or human evidence obtained. Do not equate exact testing and declaration counts with full formal coverage.
