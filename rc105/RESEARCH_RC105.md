# RC105 — sharp coupling constraints and extremality audit

16 December 2026. AI-assisted research draft. This is internal independent-method verification, not independent human peer review or a priority certificate.

## A. Exact two-label posterior coupling theorem

Let the fixed scene distribution induce two binary truth labels B,D with base rates α,β and joint-positive probability J=P(B=D=1). Let a common scene observation have finitely many possible outputs z with masses w_z≥0, sum w=1. Prescribe marginal posterior probabilities a_z,b_z∈[0,1] with Σ w a=α and Σ w b=β. (Outputs of zero mass are irrelevant.) A common stochastic observation channel realizing all these posterior pairs exists **if and only if**

    Σ_z w_z max(0,a_z+b_z−1) ≤ J ≤ Σ_z w_z min(a_z,b_z).

Necessity: given z, the posterior joint-positive mass t_z lies between those two bounds by nonnegativity of the four posterior cells. Sum over z. Sufficiency: set L_z=w_z max(0,a_z+b_z−1), U_z=w_z min(a_z,b_z); choose t_z=L_z+λ(U_z−L_z) with λ=(J−ΣL)/(ΣU−ΣL), or choose L when the denominator vanishes. The four unnormalized joint masses at z are (w_z−w_z a_z−w_z b_z+t_z, w_z b_z−t_z, w_z a_z−t_z,t_z). They are nonnegative, sum to w_z and sum over z to the original joint label distribution (1−α−β+J,β−J,α−J,J). Divide each column by its prior mass to define the channel conditional on the truth pair. On a zero-mass truth pair choose any stochastic row; for each original scene use the row of its truth pair. This realizes the desired law without modifying scene or meanings. The conclusion applies to arbitrary stochastic scene observations, NOT necessarily deterministic task-optimal trees or fixed inventory constraints.

Consequently when the two known-label posterior laws are fixed, take any coupling of them and impose the two linear inequalities above. Maximizing/minimizing each unknown-meaning score is an exact finite transportation linear program (coupling weights are variables; coefficients determined by posterior support). Specifically under a fair prior on the unknown meaning and labelled observations (z,L),

    M = 1/2 + Σ w |a−b|/2,
    C = 1/2 + Σ w (a−b)^2/[2(a+b)(2−a−b)].

At a+b∈{0,2} define the summand as zero, because both hypotheses have the same certain truth label. Derivation: given z the likelihood vectors on true and false outcomes are w(a,b) and w(1−a,1−b), respectively. Sum half their maxima for M and half the sum of squared likelihoods divided by their sum for C. The score identities require a fair **meaning-hypothesis** prior, not necessarily fair truth labels. Feasibility uses the full joint label law, not just individual base rates. For a finite posterior support the feasible polytope is compact; when nonempty the extrema are achieved by the explicit channel construction. This result is an application of the classical splitting lemma and Fréchet bounds, not a new general posterior feasibility principle.

## B. Closed sharp envelope for two fair known-label BSCs

Suppose both labels are fair signs with correlation r∈[−1,1]. Under the fixed common observation channel require that each known-label experiment is Blackwell equivalent to a BSC of correlation θ1,θ2∈(0,1], respectively. Thus their posterior sign means are ±θ_i, each with probability 1/2, by the equality of conditional-variance argument in Paper 01. Let d be the probability of opposite posterior signs. Their joint signs have masses (1−d)/2,d/2,d/2,(1−d)/2. Put s=θ1+θ2, g=|θ1−θ2|, z=min(θ1,θ2)>0. Apply A using J=(1+r)/4. The lower Fréchet sum equals ((1−d)s+dg)/4 and the upper equals 1/2−((1−d)g+ds)/4. Therefore the exact feasible interval is

    d_min=max(0,(s−1−r)/(2z)),
    d_max=min(1,(1−r−g)/(2z)).

If d_min>d_max no such pair of experiments can be jointly realized. Every d in the interval is achieved by A, including endpoints, and each individual experiment is genuinely Blackwell-equivalent to the BSC (projection to its posterior sign and conditionally resampling the common observation). If one θ=0, its posterior is identically 1/2; the other θ must be ≤1−|r|; the auxiliary sign of the zero-strength experiment has no meaning and the score is fixed. This is a feasibility restriction beyond separate marginal BSC feasibility. Example r=0.9, θ1=1, θ2=0.1: no common channel exists.

The exact score envelope follows:

    M(d)=1/2+[(1−d)g+ds]/4,
    C(d)=1/2+(1−d)g²/(8−2s²)+d s²/(8−2g²).

The first collision coefficient is defined to be zero at s=2 (necessarily g=0). These formulas follow from A by splitting the same-sign and opposite-sign cases. M and C are increasing in d, weakly for C: for s<2 compare the two collision coefficients after multiplying positive denominators; the difference numerator is proportional to (s²−g²)(4−s²−g²)≥0 because s²+g²=2(θ1²+θ2²)≤4. The s=2 endpoint has a zero same-sign coefficient and opposite coefficient 1/2. Thus evaluating both scores at d_min and d_max gives sharp attainable bounds. No claim is made of joint Blackwell ordering for unequal strengths.

### Equal-strength specialization: exact all-horizon ordering

For θ1=θ2=θ>0,

    d_min=max(0,1−(1+r)/(2θ)), d_max=min(1,(1−r)/(2θ)),
    M=1/2+θd/2, C=1/2+θ²d/2.

Same-sign cue categories have identical likelihoods under the unknown meanings; opposite signs have conditional likelihood ratio of a BSC of correlation θ after orienting the observed truth label by the first posterior sign. The orientation and original cue identity can be resampled conditionally on the reduced category independently of the unknown meaning, so the unknown-meaning experiment is exactly a BSC of correlation θ with erasure probability 1−d. In particular at fixed θ the experiment increases in Blackwell order with d (further erasure simulates smaller d). At n independent labelled observations its Bayes error is the average BSC n' error for n'~Bin(n,d), including n'=0. Under posterior sampling the nonconstant eigenvalue is θ²d and t-step return is [1+(θ²d)^t]/2. Both extreme curves are attained by the same endpoint channels for all n or t. This fills the two-dependent-label special case of P1/P2; general N partition sharp ceilings remain open.

For independent labels r=0, θ=1/2, d can range from zero to one. The two endpoints retain the same known-label BSCs but unknown-meaning MAP ranges from 1/2 to 3/4 and one-step return from 1/2 to 5/8. This improves the *unconstrained* two-label demonstration but is not a task-optimal witness. For r=0 the maximum possible MAP gap over all common θ is 1/4, and the maximum one-step return gap is 1/8: for θ≤1/2 the interval width is one; for θ≥1/2 it is 1/θ−1. Multiplying by θ/2 or θ²/2 gives the result. For θ=1 the scene channel must reveal both labels and d=(1−r)/2, so the discrepancy vanishes. For d=0 the ceiling θ≤(1+r)/2 recovers Paper 01 Proposition 4. For d=1 the symmetric anti-alignment ceiling is θ≤(1−r)/2.

## C. Independent task-optimal extremality audit

`audit.py` is an independent direct enumeration of root predicates and optional second reads on each branch, not the recursive RC101 solver. It enumerates 29 inventories and 3,477 distinct per-inventory triples of (partitions, paid counts), verifies the optimal affine loss endpoints at fees 1/48 and 1/12 and finds 8 optimal configurations at each. Using the previously proved all-optima phase, the low-fee set holds for the whole interval 0<γ<1/24. For all 15 unordered pairs of distinct balanced Boolean labels, group all 120 low-optimum policy/label cases by the exact posterior laws for each known label. The 40 same-inventory matched policy pairs, and the 66 matched pairs when different inventories are allowed, have maximum absolute MAP and return gaps exactly 1/12. The previous A/B witness attains both. No strict MAP/return rank reversal and no equal-MAP unequal-return pair occurred in this restricted matched class. These are counts of finite partition/fee configurations, not counts of human observations. The upper bound is exact by exhaustive enumeration plus normalized-policy coverage, not yet a Lean theorem about the entire enumeration. The task-optimal extremality differs from the unconstrained gap 1/4 in B.

## D. Independent-method checks and formal scope

`coupling.py` checks 6,799 rational BSC parameter/schedule fixtures, 2,303 feasible and 4,496 infeasible, and 400 arbitrary finite common-channel fixtures (balanced labels, arbitrary posterior strengths). For each feasible case it constructs the actual four-state observation channel, computes the two label likelihoods, evaluates MAP and the full two-state posterior kernel, and checks the formula and monotonicity. Exact fractions include degenerate supports, zero strengths and endpoints. The test is independent of the prior project solver but is not empirical or independent human verification. `Formal/Coupling.lean` encodes nonnegative joint cells iff Fréchet bounds, normalization and marginals, aggregate interval feasibility and prior-column reconstruction, and closed BSC interval algebra and collision coefficient ordering; the passage from posterior table to stochastic scene channel and full BSC score law have written proofs and exact tests. See current CI before asserting compilation.

## E. Priority boundary

The new feasibility theorem follows directly from known ingredients: Bayes plausibility/splitting (Kamenica & Gentzkow 2011, doi:10.1257/aer.101.6.2590) and the elementary two-event Fréchet interval. Do not claim a new foundational result about posterior beliefs. Arieli et al., *Feasible Joint Posterior Beliefs*, doi:10.1086/714993, and *Feasible joint posterior beliefs with binary signals* (https://www.sciencedirect.com/science/article/abs/pii/S0165176523001519) concern multiple agents' private signals about a common state; ours uses one common signal about two events, with a second-stage unknown-meaning test. Those different conditioning structures matter. Compare also *Robust Aggregation of Correlated Information*, doi:10.1093/restud/rdag117, about fixed marginal experiments on one common state and unknown correlation; it does not by itself establish our two-stage task-constrained witness. These comparisons are title/abstract and accessible-section checks, not exhaustive full-text novelty searches. Classical Blackwell (1951/1953), Gibbs scan and projection results remain credited. The narrower potential contribution is the sharp joint feasibility/identification envelope for this semantic experimental protocol and its precise task-optimal realization. Closely related evolutionary semantics now explicitly treats co-evolution of lexical parts and composition (Carcassi, arXiv:2606.27228); this further precludes claims that our work is the first general explanation of conservativity or emergence. Independent priority review remains mandatory before such claims.
