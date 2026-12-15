# RC99 — adversarial internal proof audit

15 December 2026. Reopened the RC98 archive and all three manuscript sources, RC96 and RC97 proof supplements and RC98 coverage ledger. This is AI-assisted internal critical review, not external independent peer review, kernel certification or global priority clearance. Status `reviewed` means the argument was examined under its stated hypotheses, not a guarantee of correctness. Historical text is retained in the RC98 source archive. No new human data.

## Claim-by-claim audit

| Claim | Reconstructed reasoning / vulnerable step | Assessment |
|---|---|---|
| P1 T1 | Jensen on block sum; majority with randomized ties; independent flips and padding give mutual garbling | Reviewed; necessity and attainability consistent. Majority constant classical. |
| P1 T2 | Equality of second moments under mutual garbling forces posterior mean ±θ; nullspace orthogonality; explicit pseudoinverse channel | Reviewed. Distinct signs on positive mass, symmetry, fairness and finite source necessary. |
| P1 P3 | Aggregate joint distribution by posterior sign; positive separation slack; reconstruct conditional channel | Reviewed. Remove zero-mass cues. θ=0 excluded. |
| P1 P4 | Support function of achievable moments; normalize separating direction; compactness | Reviewed. Classical convex duality; balanced pair expression correct. |
| P1 finite-sample and RC97 | Condition on informative positions; binomial mixture and Hellinger upper bound; couple counts for strictness | Reviewed. Strictness proof uses positive probability of lower count zero and higher count positive for d1<d2, including endpoints. |
| P1 P5 | Uniform image fibers, additive independent noise, uniform alternative model | Reviewed. Independence across distinct forms and uniform latent law required. |
| P1 RC96 B1/B2 | Random independent competing codewords; integrate tie count; Chernoff/Stirling and LLN | Reviewed; classical random-coding result, not standalone novelty. Critical rate not covered. |
| P1 RC94 entailment | Conditional expectation difference nonnegative for nested indicators | Reviewed. Fair truth labels impossible for strict nested events of unequal probability. |
| P2 L1 | Walsh characters diagonalize coordinate retention and independent BSC | Reviewed; classical product-noise spectral argument. |
| P2 T2/T3 | Fréchet upper/lower inclusion bounds; feasible count mixtures; uniform subset sampling | Reviewed. Maximizing subset can be fixed and each endpoint realized round by round; fixed budget constraints essential. |
| P2 T4 | Proper marginal cancellation forces parity coefficient; triangle inequality and nonnegative polynomial superadditivity; common mass at one point | Reviewed. At t=1 coefficient remainder zero; sharpness uses deterministic initial teacher. |
| P2 T5 | Equal degrees force complementary edge weights; convex hull and factored differences | Reviewed. Exact result only n=4,b=2; do not infer general TV diameter. |
| P2 T6 | Annihilator of kernel = row space; independent additive noise gives difference of independent draws | Reviewed. Noisy product formula requires independent rows; p>2 needs target character family. |
| P2 four-form transfer | Explicit binary row spans and distinct Fourier characters | Reviewed. Structural model assumed; training equivalence not psychological equivalence. |
| P2 RC94 Gibbs comparison | Noisy binary posterior kernel is mixture of retention kernels; singleton mode largest | Reviewed in product model. Does not extend directly to dependent priors. |
| P2 RC96 A1 | Uniform counts of regular nearest projections; irregular exact completions; equal fiber sizes | Reviewed. Uniform within class and MAP tie policy indispensable. |
| P2 RC96 A2/A3 | Full-support observations imply common reachable class, substochastic Q and convergent inverse; maximum covering radius | Reviewed. q strictly interior and R>1. |
| P2 RC96 A4/A5 | Monotonicity of nonnegative renewal series; reset mixing | Reviewed. Do not extend quotient monotonicity to nonlinear classes without proof. |
| P2 RC96 D1 | Sum powered full-hypothesis likelihoods by coset; finite limit | Reviewed. Power and marginalization do not commute. |
| P2 RC96 D2/D3, RC97 B | Derive two-state chain, symmetric orbit decomposition, sign of L-s; asymmetric counterexample | Reviewed; highest-priority expert check. General channel sign not determined by β alone. |
| P2 RC97 A | Union of maximizing hypotheses equals stationary support; stationary mass one iff strict regular maxima | Reviewed. At a tie uniform choice includes irregular states. Not new general Markov-chain theory. |
| P3 T1 | Cut signatures, rearrangement over price sets, strict inversion, positive missing-cut regret, free refinement, secant bound | Reviewed. Independent price and finite distinct scores critical. |
| P3 T2 | Competing gains a0*v and D_min-B*v; minimax intersection | Reviewed. Both comparisons use an admissible inventory and the same original policy. |
| P3 T3 | Concavity low-fee envelope; truncate and combine affine lower bounds | Reviewed. Strict gap only away from critical fee; no assertion of a unique policy. |
| P3 robustness | Uniform TV bound and probability of any bit flip by union bound | Reviewed, conditional flip bound and fixed policy class required. |
| P3 exact four-scene optimum | Injective matchings; noninjective affine utility envelope yields contiguous assignment | Reviewed. Fixed decoder includes expected fees in intercept; arbitrary price-independent scene law. |
| P3 RC96 C1/C2 | Finite inventory subsequence + Lipschitz continuity + measurable choice; uniform truncation gap | Reviewed. No compactness claim for infinite inventories. |
| P3 RC96 C3 | Integrate capped adjacent triangular regret; root and paid-lookup mass | Reviewed; exact uniform-price example. |
| P3 RC97 | Harmonic clipping bound, midpoint attainment, atomless approximation, geometry tradeoff | Reviewed. Equal masses and m=2 required. |
| COMBO E1 | Tower identity, collision bounds, exchangeable block transition | Reviewed. Requires same learner/teacher channel and symmetric blocks; no endogenous lexicon mechanism. |

## Concrete changes

1. P1 text said “minimum-likelihood classifier”; corrected to maximum-likelihood/Bayes classifier. Error formula still uses the minimum of the two likelihoods, which is not the decision rule.
2. Removed unverified exact proposition-number attributions to Rydel in the current P1/P2 manuscript prose; the title, author and arXiv identifier were located via search metadata, but the full preprint could not be opened here. Retain the comparison at title/abstract level and keep the prior text in RC98.
3. New P1 counterexample below makes the multiway limitation explicit. Same full source law and same per-candidate binary experiment, all pair distances identical; not the same multiway accuracy. This is a new derivation within this project; priority not cleared.
4. Added classical and closely related precedents to all manuscripts; see PRIORITY_RC99.md. No claim has been upgraded to world-first.

## P1-99: explicit higher-order obstruction under matched pairwise geometry

Let X be uniform on {-1,1}^4. Let μ be one of the uniform distributions on all 16 sign vectors, the 8 even-parity vectors, or the 8 odd-parity vectors. For 0<θ≤1/4 define P(Z=z|X=x)=μ(z)(1+θ z·x). This is nonnegative since |z·x|≤4; it sums to one since every coordinate of μ has mean zero. The cue has marginal μ and E[X_i|Z=z]=θ z_i by orthogonality of independent fair X. Each known-label experiment is mutually garblable with BSC((1+θ)/2): project onto z_i and resample z conditional on z_i for the reverse. All pairwise disagreements are exactly 1/2 because each two-coordinate marginal is uniform under all three choices. Each hypothesis is identifiable, and the pairwise error curves match for every sample size.

Yet for a uniform true hypothesis among four and one labelled trial, ML success is

S_1 = (1/4) Σ_{z,y} max_i P(Z=z,Y_i=y) = (1+θ[1−μ(all signs identical)])/4.

For a mixed sign vector both labels attain max conditional likelihood (1+θ)/2; for an all-equal sign vector the sum of the two maxima is 1. The probability of all-equal signs is 1/8 for uniform, 1/4 for even parity and 0 for odd parity. Hence

S_even=(1+3θ/4)/4, S_uniform=(1+7θ/8)/4, S_odd=(1+θ)/4.

At θ=1/4 these equal 19/64, 39/128, and 5/16 respectively (29.6875%, 30.46875%, 31.25%). Adjacent differences are θ/32. The cue alphabets can be padded with independent fair bits to 16 labels, preserving the uniform cue marginal, posterior signs and accuracy. Thus full multiway generalization requires higher-order cue geometry, even with matched source, alphabet size, individual BSC and all pairwise learning curves. This is not a human-learning claim. `verify_rc99.py` computes these values from the actual joint law.

## Independent-in-implementation computations

`verify_rc99.py` was executed: 4,781 passing exact rational assertions, no failure. P1 constructs the full joint laws rather than inserting the Bayes error formula; P2 constructs transition rows from conditional probabilities for symmetric channels containing noisy, uninformative and perfectly informative outcomes and tests β=1/2,1,2,3,4; P3 enumerates every full-sized inventory and optimizes all nonrepeated adaptive trees on 12 generated unequal-mass finite instances (4–5 scenes, 2–3 predicates), checks the one-read uniform gap, low-fee architecture and a fee strictly below B but above the theoretical upper bound for Γ. Padding smaller inventories with unused predicates cannot worsen optimum; the tests do not independently certify every policy-level assertion. Random seed 99; exact arithmetic; synthetic, not a replication on participants.

The full proof statements and remaining formal gaps stay listed in RC98_COVERAGE.md. No Lean executable or external reviewer sign-off was obtained. No proof certificate or acceptance claim.
