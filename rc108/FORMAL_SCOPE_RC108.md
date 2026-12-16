# RC108 claim ledger (candidate code; CI controls certification)

| Area | Candidate declarations | Remaining bridge |
|---|---|---|
| New task/semantic frontier | `RC108.contrast_stability`, `price_regret_bound`, `knapsack_dual`, `knapsack_threshold_optimal` | Pointwise favorable-mass reduction, greedy existence, aggregation over price law and continuum quantile selection are analytical. |
| Actual labelled-channel bound | `RC108TV.labelledTV_contrast`, `labelledTV_garble`, `action_channel_identity`, `actual_channel_regret`, `common_noise_tv`, `suffix_variation` | The ordered-price bin reduction and multi-price/measure-theoretic integration are analytical. |
| Paper 01 finite LP | `RC108Feasibility.posterior_lp_iff`, `channel_stochastic`, `channel_factorization` | Handles arbitrary finite feature family with specified output weights; partition separation and Blackwell matching must be connected to the general result. |
| Paper 01 positive-signal criterion | `RC108Feasibility.positive_feasibility_iff`, `centered_witnesses`, `positive_signal`, `perturb_feasible` | Finite moment range formulation with centered prior and direction weights; covariance pseudoinverse equivalence, exact majority ceiling and multiway asymptotic threshold remain separate. |
| Paper 03 general value bound | `RC108Decision.full_information_value`, `jensen_gap_bound`, `secant_payoff` | Actual finite conditional scene law; adaptive-tree normalization, general all-optima architecture, arbitrary price-law integration still not end-to-end. |
| Product acquisition | `RC108.overlap_lower` | Asymptotic amplification uses classical Chernoff theorem in prose, not an encoded Chernoff limit. |

Paper 02 full Walsh basis, fixed-budget convex-hull attainment, finite-field row-space/quotient transfer and general powered-orbit monotonicity remain open for complete Lean integration. No declaration count is a proof-completeness percentage. Exact tests independently check numerical cases, not arbitrary-input proofs. Current source gate is not proof of compiler acceptance. See GitHub Actions for the tested commit, and RC107 for the most recent prior certified package unless an RC108 green run is explicitly recorded.
