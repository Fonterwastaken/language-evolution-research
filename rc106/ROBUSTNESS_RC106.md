# RC106 — assumption attack: what survives noisy evidence, prior skew and correlated errors

Status: internally cross-checked mathematical extensions of RC105. No independent human review, new participants, or claim of established priority. The key distinction is between a theorem that survives a relaxed assumption and a theorem that is false without it.

## 1. Main three-paper witness survives arbitrary interior meaning priors and symmetric label noise

Keep RC102's two low-fee optimal deterministic policies A and B, four equally likely scenes and three equally likely prices; truth functions b=1 on {1,2}, d=1 on {1,3}. The prior on the unknown meaning is now p in (0,1), and the observed truth label is flipped independently with probability e in [0,1/2]. The scene task and query costs are unchanged; noise here is in the subsequent learning label, not the task's predicate read. The observed transcript includes the price and cell. Both policies remain optimal under their original task assumptions, and the two separate known-label experiments remain Blackwell equivalent across arms, even if the known label is the noisy label: apply the same stochastic label flip to their matched joint laws and preserve the common category reconstruction.

### Exact structural comparison, stronger than two scalar scores

For each cell write (size, number of b-positive scenes, number of d-positive scenes). Directly from the published partitions:

| Cell type | A count | B count |
|---|---:|---:|
| (2,1,1) | 3 | 3 |
| (2,2,1) | 1 | 1 |
| (1,0,0) | 2 | 1 |
| (1,1,1) | 1 | 0 |
| (1,0,1) | 1 | 2 |
| (1,1,0) | 0 | 1 |

Each cell has probability size/12 independent of the meaning. The common part of the two experiments is exactly 10/12 of the mass (the common cells, after grouping identical types and relabelling output identities). The remaining 2/12 is uninformative in A (equal truth labels), but reveals the meaning through a BSC with flip probability e in B (opposite truth labels, orient by the observed cell identity). The identity of each cell within a grouped type can be reconstructed by meaning-independent conditional sampling. Thus there is a literal common garbling B→A: leave the common part unchanged and replace the extra BSC output by a meaning-independent draw from A's extra equal-label experiment, then restore the cell names. This is a Blackwell domination of the **unknown-meaning** experiment for these specific policies. It is not a general statement about all matched-known-label channels. Its product version gives domination for every number of independent trials, every decision loss, and every prior. Strict informativeness when e<1/2 follows from the strict posterior-collision gap below. This closes a substantive gap: the original comparison was not merely one-shot MAP and posterior sampling at a fair prior.

### Sharp robustness formulas

Write z=e+(1−2e)p. Let M and C be prior-weighted MAP success and prior-weighted posterior-sampling agreement. Then

    M_B − M_A = max(0,min(p,1−p)−e)/6,
    C_B − C_A = p²(1−p)²(1−2e)²/[3 z(1−z)].

Proof. In the equal-label extra cell, the posterior equals the prior: M=max(p,1−p) and C=p²+(1−p)². In the opposite-label cell, the BSC MAP success is max(p,1−p,1−e): either always choose the more likely meaning or follow the oriented observation (the reversed rule cannot improve when e≤1/2). The posterior variance in that cell is p²(1−p)²(1−2e)²/[z(1−z)]: compute P(H=1|Y=1)=p(1−e)/z and P(H=1|Y=0)=pe/(1−z), then use the two-point variance formula. Expected posterior collision is the prior collision plus twice the posterior variance. Multiply each difference by 1/6. Since 0<p<1, z lies strictly in (0,1). At p=1/2,e=0 the gaps equal 1/12, as before. At e=1/2 both experiments contain no information about the unknown meaning (conditional on the meaning-independent transcript), so both differences vanish. At a degenerate prior both scores are one and differences are zero. No division at a zero marginal is needed. □

Consequences: posterior recovery remains strictly higher for **every** nondegenerate meaning prior and every e<1/2. MAP can tie if the prior is sufficiently skewed, but the informative experiment remains Blackwell superior. Even when one-trial MAP ties, for 0<e<1/2 and 0<p<1 some finite n gives strict improvement: on the extra-tag event in every trial (probability (1/6)^n), A has no information, whereas B observes n independent BSCs. For n satisfying ((1−e)/e)^n > max(p/(1−p),(1−p)/p), positive-probability observations change the optimal action in each direction and reduce Bayes error strictly. For e=0, one trial suffices. Other tag sequences cannot reverse the inequality by data processing. These are exact conditional-model statements, not psycholinguistic estimates.

## 2. General noisy truth-label acquisition: arbitrary prior, arbitrary common scene channel

Let the two deterministic truth functions disagree with scene probability D. Use independent fresh scenes, same unknown meaning for all trials, prior p, and symmetric independent label flip e. Define

    B_k(p,e)=Σ_{j=0}^k binom(k,j) min(p(1−e)^j e^(k−j),(1−p)e^j(1−e)^(k−j)).

The full-scene n-trial Bayes error is exactly

    E_full(n)=Σ_{k=0}^n binom(n,k) D^k(1−D)^(n−k) B_k(p,e).

Given the observed scenes, the number k of disagreement scenes is binomial and independent of the meaning. On agreement scenes the label is uninformative; on disagreement scenes orient the label by the first meaning to obtain k independent BSC observations. The rest of the full transcript is ancillary given k and the oriented labels. This proves the formula including degenerate D,e using the usual empty-product convention. For any common scene channel the full-scene likelihood garbles to the channel plus noisy label and then to noisy label alone. The label-only error is the binomial overlap with rates e+(1−2e)α and e+(1−2e)β, weighted by p,1−p. All intermediate risks occur via the continuous reveal/erase family. Same proof of monotonicity as RC104. The one-trial TV identity for nested truths becomes TV=(1−2e)D. But TV is not the Bayes error at a skewed prior: with α=1/4, β=3/4, D=1/2 and p=4/5,e=0, full-scene error is 1/10 while label-only error is 1/5. Thus the original one-shot nested invariance requires equal meaning priors; we retain the TV identity, not a false prior-free MAP statement.

## 3. Remove independent fair-feature and independent-error assumptions separately

### 3a. Arbitrary biased independent binary features and heterogeneous observation quality

Let the prior factor as independent nondegenerate Bernoulli coordinates with means m_i. The mask O is drawn independently of X and observed, and conditional on O each observed coordinate is passed through an arbitrary finite coordinate-specific channel, independently across coordinates. A matched Bayesian learner samples the whole X from the posterior. Normalize centered coordinate functions f_i=(X_i−m_i)/sqrt(m_i(1−m_i)). Define r_i(O)=Var(E[f_i|Y_i,O]) in [0,1]. For each S the product f_S=∏_{i∈S}f_i is an eigenfunction of the posterior-sampling kernel with eigenvalue

    λ_S=Σ_{O⊇S} P(O)∏_{i∈S}r_i(O).

Proof: these product functions are an orthonormal basis by independence. For a fixed O the posterior factors; unobserved coordinates have conditional mean zero, while a binary coordinate posterior kernel maps its centered mean-zero one-dimensional subspace into itself with eigenvalue E[(E[f_i|Y_i,O])²], by the posterior bilinear identity and stationary prior. Tensoring these coordinate kernels yields the formula. Thus the Walsh formula is a special case, and matched singleton exposure alone does not ensure matched singleton eigenvalues if observation quality varies with O. If r_i is fixed per coordinate regardless of mask, the exact operator diameter from RC105 unequal-exposure applies with a^|S| replaced by ∏r_i. This product-channel tensorization is standard mathematics.

### 3b. Correlated errors with independent uniform signs

Return to uniform fair independent signs X_i. Conditional on O, let E_O be an arbitrary random sign vector independent of X (errors may be mutually dependent); observe Y_i=X_i E_i for i∈O. For every Walsh character χ_S, the exact eigenvalue is

    λ_S=Σ_{O⊇S} P(O) (E[∏_{i∈S}E_i | O])².

Proof: conditional on O, Y is uniform over its sign cube and independent of the noise vector, since X_O is uniform. Given Y=y, X_O=yE_O in distribution; unobserved coordinates are independent fair signs. Therefore E[χ_S(X)|O,Y]=0 for S not contained in O, and otherwise equals χ_S(Y) times the conditional noise parity mean. Averaging this posterior expectation over Y conditional on the original X multiplies by the same noise parity mean. Mixing over O gives the formula. This is finite-group convolution/tensor Fourier analysis, not a new general Fourier theorem. It reduces to the old formula only for independent equal-quality errors.

**Sharp two-bit failure of marginal error control.** Always observe both coordinates, let each sign be correct with probability q∈[1/2,1]. The joint noise parity mean t is in [4q−3,1] by Fréchet, and all values in that interval occur. Consequently the parity eigenvalue has the exact attainable range [max(0,4q−3)^2,1]. At q=3/4, the independent-noise value is 1/16, but the same per-coordinate BSCs allow parity eigenvalues zero or one. Common noise can preserve parity perfectly despite individual errors. The two-bit distributions achieving the endpoints have weights (1−2ρ+t,1−t,1−t,1+2ρ+t)/4, ρ=2q−1, in sign order (--,-+,+-,++). For the minimum take t=max(0,2ρ−1), for the maximum t=1. This proves an identification failure even with the *full mask distribution fixed*. The original matched-schedule theorem must control the joint noise law, not just individual accuracies. If the true prior is nonuniform and errors correlated, neither this formula nor the tensor product formula follows without new work.

## 4. Informative selection and approximate learners: a theorem that fails and a quantitative repair

Exogeneity of the mask cannot simply be dropped. With two independent fair signs and fixed one-bit budget, choose either coordinate equally often independently of X: first-coordinate retention eigenvalue is 1/2. Alternatively choose coordinate 1 iff X_1=+1 and coordinate 2 otherwise. The mask distribution (one half each) and budget are identical, but the mask itself reveals X_1, so that eigenvalue is one. Both use a correctly specified posterior; no invariant-prior violation. If the learner ignores selection information it uses a different likelihood and cannot invoke the posterior-sampling invariant-prior theorem. This example requires observable mask identity and genuinely informative assignment. The appropriate real experiment either randomizes masks independently or includes mask identity/selection in the likelihood, not an independence assumption by fiat.

For arbitrary finite joint laws P(X,Y),Q(X,Y), define augmented pair laws J_P(x,x',y)=P(x,y)P(x'|y), and J_Q similarly (choose arbitrary posterior at null outputs). By triangle inequality,

    TV(J_P,J_Q) ≤ TV(P,Q)+Σ_y Q_Y(y) TV(P(.|y),Q(.|y)) ≤ 3 TV(P,Q).

The second inequality follows by inserting P(x,y)=P_Y(y)P(x|y) in the conditional difference: the weighted conditional L1 difference is at most ||P−Q||_1+||P_Y−Q_Y||_1 ≤2||P−Q||_1. This remains true at null outputs. Marginalize y to bound the prior-weighted transition pair law. In particular with a fixed prior π and average teacher-row TV ≤δ, prior-weighted return changes by at most 3δ. For π_min>0, the max row-TV of the matched posterior kernels is ≤min(1,3δ/π_min), since their first marginal is the same prior. These are sufficient, not claimed sharp, stability constants.

More generally suppose an approximate learner yields a kernel K' whose maximum row-TV from K is ≤ε. For any initial distribution, t-step TV discrepancy is at most min(1,tε) by the triangle inequality and stochastic contraction. If K has Doeblin minorization κ>0, the one-step recursion is d_{t+1}≤(1−κ)d_t+ε, giving min(1,ε[1−(1−κ)^t]/κ) for common initialization. For stationary laws π' of K' and π of K, the same inequality gives TV(π',π)≤min(1,ε/κ). The reference K can be reducible if κ=0, in which case only the finite-horizon bound is asserted. This is standard perturbation theory, not evidence that humans are near Bayesian. If a positive predicted contrast exceeds twice the applicable error budget it survives approximate learning; otherwise no robustness claim. No arbitrary MAP or bounded rationality equivalence is asserted.

## 5. Exact cost margin in Paper 03, and what perturbation can erase it

In the original normalized four-scene model, regret units are r/72 and paid reads p/12. For all deterministic nonredundant policies, independent enumeration gives Pareto frontiers: injective and non-two-cut classes [(0,4),(1,2),(2,0)]; noninjective and two-cut classes [(1,0)]. This also has a short analytic justification: r=0 requires p≥4 by the phase theorem; r=1,p=0 is a two-cut optimum for high fee so is excluded from non-two-cut class; any useful paid split consumes at least two state counts, so the remaining cases lie above the frontier. Noninjective policies have r≥1 (zero regret at all prices distinguishes all states) and two-cut policies are noninjective; (1,0) is attained. The injective inventory (6,12) attains (0,4) by A, (1,2) by partitions 03/12, 01/23, 0/12/3, and (2,0) by 03/12, 01/23, 03/12. Thus the exact gap between the winning architecture and the best wrong architecture is

    Δ_low=1/72−γ/3             (0<γ<1/24),
    Δ_high=min(γ/3−1/72,1/72) (γ>1/24).

For high γ the non-two-cut cost min(γ/3,1/72+γ/6,1/36) reduces to min(γ/3,1/36) (the middle point is collinear); subtract 1/72. If every fixed policy's expected loss changes by at most ε, the architecture conclusion survives strictly if 2ε<Δ. For pure scene-price perturbations of TV distance d in the same fixed policy class, take ε=(1+γ)d. For per-read coupled noise, use the union bound of at most two reads and the same bounded loss, provided the policies can be evaluated under the common perturbed transcript space. At γ=1/48, d<1/294 is sufficient (approximately 0.00340); at γ=1/12, d<1/156 (approximately 0.00641). These conservative radii explicitly show fragility near the phase boundary. No claim that the exact critical value is invariant under perturbation, or that optimal actions are themselves meanings. Do not mix the independent noisy *training labels* in §1 with noisy predicate reads in the task.

## 6. Review design and priority boundaries

Predeclare the whole training set as the observation unit; verify the separate known-label posterior laws empirically before comparing unknown-meaning learning. Independently estimate the relevant joint noise parity or dependence, and compare the Bayesian, MAP and bounded learner predictions on held-out data. Hold prior elicitation and noise calibration apart from the main test. A nonzero immediate MAP contrast is not a necessary consequence of a skewed prior; use learning curves and transfer tests. Randomize observable masks or explicitly model selection. For the architecture experiment, manipulate fees away from the boundary and calibrate actual scene/price distribution and read errors; report whether the estimated perturbation is below the sufficient radius, not merely whether the toy threshold was reproduced. These designs remain proposed, not implemented with participants.

The general Fourier operator and tensor product tools are classical (Ryan O'Donnell, *Analysis of Boolean Functions*, 2014, §2.4; see https://www.cs.cmu.edu/~odonnell/ and https://yuvalfilmus.cs.technion.ac.il/Courses/BooleanFunctionAnalysis/2021/LectureNotes.pdf). The posterior-sampling comparison builds on Blackwell/data processing and the fixed-prior Gibbs connection already cited in the project. The finite cost margin uses the project's normalized model and elementary bounded-loss stability. The more specific potential contribution is the exact Blackwell relation, all-prior/noisy-label closed gaps, and all-horizon comparison for the *task-optimal matched-known-label* witness, together with the explicit failure cases for alternative mechanisms. Literature review is limited; this does not certify priority. The new proofs have not been independently reviewed or fully formalized in Lean. `robustness.py` independently constructs finite likelihoods and kernels using rational arithmetic; 4,145 assertions passed, covering 819 prior/noise pairs, random noisy full-scene experiments, correlated noise and biased product priors, informative selection, posterior stability and all 3,477 policies for the architecture frontiers. These are synthetic mathematical checks, not data about people.

## 7. All-prior classification beyond the A/B example

[BLACKWELL_CATALOGUE.md](BLACKWELL_CATALOGUE.md) supplies a stronger finite audit: among all 480 matched noiseless low-fee comparisons for all 91 distinct nonconstant truth-function pairs, 404 are Blackwell equivalent and 76 strictly ordered; none incomparable. The exact risk-breakpoint test uses 1,987 evaluations; 14 distinct rational stochastic garbling matrices certify both likelihood rows for all strict comparisons. 32 strict pairs tie at fair-prior one-trial MAP. This is exact classification only of the stated finite class, not a universal order over languages or noisy models. The matrices are in blackwell_catalogue_results.json.
