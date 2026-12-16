# RC151 — claim-to-proof audit and closure gates

## Measurement and compiler evidence

Entry RC146: 359 main declarations, 263 with earlier full project audit and 53 with subsequent individual module audits, total 316. RC146 run 49766948822, job 153316644970, later audited 66 main declarations across 11 new modules, all passed: RC118Storage 8, RC118Parametric 12, RC119Frontier 3, RC122Posterior 7, RC124SpectralEnergy 1, RC125HiddenSeed 5, RC131CutGeometry 5, RC132TraceCapacity 7, RC136Majority 6, RC136Pruning 5, RC136Syndrome 7. These 11 source files are byte-identical at RC150. Thus 329 main declarations have prior audit evidence, plus 8 separate bridge declarations. RC150 source audit list has 397 distinct names, 68 main declarations without positive audit evidence. The full latest project build is not yet accepted. Do not mix the 263-declaration full audit at its earlier commit with the 66-declaration partial audit as if a single 329-declaration aggregate run passed.

## Claim mapping

| Manuscript claim | Formal anchor and status | Remaining exact scope |
|---|---|---|
| P01, positive-signal moment feasibility | RC108Feasibility.posterior_lp_iff, perturb_feasible, positive_feasibility_iff (earlier full audit) | Generic finite moment assumptions, not independent-sign threshold by itself |
| P01, universal sharp threshold | RC136Majority.binomial_even/odd (partial audit); RC139.uniform_pivot_even/odd and RC147.majority_channel (candidates) | Compile actual cube pairing and gauge construction; formalize zero-profile necessity, identify normalized strength with central coefficient, and derive labelled-TV from actual posterior |
| P01, sharp equidistant multiway interval | RC131.weighted_cut_interval (partial audit), RC112.one_shot_four_bounds (earlier full audit) | General attaining distributions and actual multiway Bayes success still analytical |
| P01, matched quantifier intervention | RC115 finite certificate (earlier full audit); RC131.identical_experiment_chance (partial audit) | Human cue calibration and learning not established |
| P02, actual finite-group posterior multiplier | RC122Posterior.actual_character_eigen and invisible_character_zero; RC124.posterior_character_energy; RC136Syndrome.moment_image_factor (partial audit) | RC140.actual_image_multiplier and RC149.actual_unitary_syndrome candidates; field-specific character basis and row-space identification remain analytical |
| P02, matched schedule marginals | Earlier Walsh proofs and finite schedule certificates; general fixed-budget and temporal extremal formulas analytical | General sharp attainment and temporal coupling not fully mechanized |
| P03, original finite frontier | RC110.exact_frontier (earlier full audit) | Only the original normalized finite model |
| P03, all-budget parameter family | RC118Param.family_affine_bounds/family_entry_cost (partial audit), RC122.exact_full_frontier (candidate) | Last reported algebraic goal repaired in RC148; exact-commit build needed |
| P03, raw-inventory equivalence | RC141.raw_partition_covered, RC145.raw_feasible_iff/exact_raw_frontier and RC150.two_mask_normalization (candidates) | Finite normalized policy mixture model; arbitrary almost-sure termination and measurable seed push-forward remain analytical |
| P03, hidden seed and storage | RC125.hidden_mixture_tv/seed_recovery, RC132.actual_hidden_trace_tv/randomized_storage_lower (partial audit) | Assumptions of independent seed, full observable trace, nonconstant root and finite seed support; no claim under arbitrary partial/noisy traces |

## Physical units for P03

For q in (0,1/5], set r=(1-4q)/q≥1. The actual probability vector is q(r,1,1,2). For scene scores (0,1/3,2/3,1) and prices (1/6,1/2,2/3+d), each of the positive and negative weighted scene margins is q times the corresponding normalized pos/neg value. Summing over each terminal cell and using min(q a,q b)=q min(a,b) for q>0 yields actual gross regret q*realReg. For contrast (0,-q,-q,2q), summing absolute cell contrasts gives q*tvNum. Weighted mixtures preserve these equalities. Thus actual budget B corresponds to normalized B/q and actual minimum TV equals q*frontier(d,g,w1,w2,w3,B/q). This is an analytical scaling bridge; the Lean IsLeast statement is still in normalized units. For the original q=1/5,d=1/6,w1=w2=w3=1/3 case, B0=1/90. For the distinct d=1/12 case, B0=1/180 and there is a second slope regime. Do not conflate these examples.

## Release gate

RC138 fixes all errors reported by the last available build, but the latest candidate run is still executing. RC139–141 now have explicit end-to-end candidate declarations for the channel, actual coset grouping and finite raw-tree normalization respectively, but not a full kernel-verified proof of every claimed generalization. RC142 depends on successful exact_full_frontier and exact_raw_frontier builds. RC143 is a claim-level scope map, not an independent referee or full equivalence audit. RC144 requires an exact final checkout, source gate, full Lean build, all axiom reports, RC101 bridge audit and reproducibility workflows. None of the seven package-level gates is declared entirely closed. No human data or independent review, no verified priority. No claim of breakthrough.
