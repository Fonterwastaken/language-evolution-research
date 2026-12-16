# RC107 — model-level formalization and remaining scope

This ledger distinguishes actual checked Lean declarations from full manuscript coverage. The exact code commit and CI evidence in VERIFICATION_RC107.md control certification. The previous historical ledgers are retained. The mathematical priority claim is not certified by Lean.

## Model-level changes

| Area | Formal declaration or module | What is established; boundary |
|---|---|---|
| Finite A/B witness | `RC107.aligned_cells`, `aligned_vectors`, `aligned_likelihood_A`, `aligned_likelihood_B` | Exact cell multiset and concrete noisy likelihood alignment, including common rows and the two exclusive cells. |
| A/B comparison | `RC107.tagged_nonnegative`, `tagged_rows`, `tagged_dominance`, `decision_pullback` | A common stochastic garbling of the tagged binary experiment and utility-preserving rule pullback for arbitrary priors/utilities. |
| Noisy learning | `RC107Horizon.bsc_map_gap`, `RC107.bsc_collision_gap`, `strict_noisy_return` | Binary MAP and posterior collision score identities and strict positivity on the specified interior. The scalar identities require their specified normalization; the full raw-channel posterior bridge is a written derivation. |
| Arbitrary horizon | `RC107Horizon.all_horizon_garbling`, `tagged_all_horizons` | Recursive product likelihood overlap inequality for every natural horizon and prior weight; no finite horizon cap. |
| Catalogue | `RC107Catalogue.all_certificates_valid`, `certificate_garbling`, `all_catalogue_comparable`, `optimal_canonical_comparable` | Fourteen exact stochastic matrices and comparability of canonical count vectors for every matched pair in the seven-partition, fourteen-label catalogue. Exact raw-to-canonical posterior resampling and strict-case counts are separate Python/prose results; RC105 supplies the finite optimal-policy reduction. |
| Stationarity | `RC107Stationary.stationary_exists_unique` | Existence and uniqueness in the probability simplex for arbitrary finite stochastic matrix with positive common minorization. No assumed stationary distribution. The older explicit resolvent formula is not yet encoded. |
| Spectral extension | `RC107Spectral.noise_character`, `mask_character`, `eigen_iterate` | Finite-group character identity and mask mixture under the stated convolution/action model; powers of an eigenfunction. Not a complete orthonormal-basis / model derivation for all manuscript settings. |
| Powered orbit | `RC107Spectral.orbit_interior`, `orbit_sign_unconditional` | Denominator positivity and sign for the stipulated two-class orbit; not the general orbit decomposition and beta monotonicity theorem. |
| Architecture robustness | `RC107Architecture.all_margins`, `wrong_low_lower`, `wrong_high_lower`, `wrong_high_witnesses`, `architecture_low_stable`, `architecture_high_stable` | Exact normalized four-scene loss frontiers, witnesses, and exclusion of wrong architecture under bounded cost perturbation. Not arbitrary inventories or price measures. |
| Error dependence | `RC107.parity_feasible`, `parity_square_bounds`, `finite_horizon_stability` | Feasible pairwise parity range and squared bounds; iterative scalar perturbation bound. Not a mechanization of every step of the general noisy acquisition argument. |

## Manuscript-level obligations still open

- Paper 01: complete general independent/dependent-label feasibility and attainment, covariance/LP duality, raw-to-canonical Blackwell equivalence integrated with all-case certificate, finite-field Bayes factor, exact multiway and asymptotic threshold. Prose derivations are not automatically compiler certificates.
- Paper 02: Walsh orthogonality/completeness and model derivation, exact arbitrary-marginal fixed-budget polytope and attainment, sharp operator/TV bounds, row-space/quotient transfer and resolvent series, general powered symmetric-orbit decomposition and monotonicity. The new finite stationary existence/uniqueness and single-orbit denominator results resolve specific earlier gaps, not all of these.
- Paper 03: general n/continuous-price policy class, existence, refinement and phase theorem, all-price coexistence and atomless integral. Normalized four-scene model is the appropriate scope of the existing exact decision-tree certificate.
- Cross-paper result: integration of all semantic posterior bridge steps, arbitrary noisy deterministic acquisition and joint-law/learner perturbation (beyond the specific identities above) and applicability to human learning.

## Publication scope

Freeze the narrow finite task-optimal counterexample with stated normalization and noise assumptions for independent mathematical review. Do not equate complete CI for the encoded library with complete formalization of all three original manuscripts. Global priority, independent specialist review, and genuine human-learning evidence are not inferred from passing Lean. See PRIORITY_RC107.md and PUBLICATION_GATE.md.
