---
title: "Matched exposure and exact transient transmission bounds"
author: "Konrad Spyrka"
date: "16 December 2026"
status: "RC118 consolidated review candidate; extensive AI assistance; not independently reviewed"
---

# Abstract

With a fair product prior, posterior resampling and known observation masks, matching individual exposure probabilities does not determine transient mode retention. We derive exact spectra and sharp operator diameters, including arbitrary unequal marginals under fixed budgets and exogenous temporal dependence. Arbitrary finite-field linear measurements with correlated additive noise require conditional syndrome moments. The common prior remains stationary; the results do not establish different historical stationary language distributions. We specify a chain-level empirical estimand and quantify design feasibility.

**Scope.** Mathematical claims are conditional on their explicit model. No new human participants have been recruited; secondary analyses and proposed experiments are identified separately. See [review gate](rc118/REVIEW_GATE.md) for precise verification and remaining obligations.


# 1. Observation model

Let $X\in\{-1,1\}^n$ be the teacher's assignment of binary labels to meanings. The learner has the uniform prior on all assignments. A schedule $O\subseteq\{1,\ldots,n\}$ is drawn independently of $X$; the learner knows $O$ and observes each included label through independent binary symmetric noise with accuracy $q\in[1/2,1]$. It samples the complete assignment from the exact posterior. Let $K_P$ be the transition operator for schedule law $P$ and set $a=(2q-1)^2$. Independent schedules and reconstruction draws are used in each generation.

**Lemma 1 (spectrum).** For the Walsh character $\chi_S(x)=\prod_{i\in S}x_i$,

$$K_P\chi_S=\lambda_P(S)\chi_S,\qquad \lambda_P(S)=a^{|S|}\Pr_P(S\subseteq O).$$

*Proof.* If any coordinate in $S$ is not observed its posterior sign is independently fair, so the conditional expectation vanishes. Otherwise the forward noise and posterior sampling multiply each sign's conditional mean by $(2q-1)^2$. Independence gives the product. Averaging over schedules proves the formula. The characters form an orthonormal basis for the uniform law. $\square$

All kernels share that stationary law, though they can be reducible (for example, noiseless observation of a fixed coordinate). This diagonalization is a standard finite-product consequence of Bayesian posterior-sampling dynamics [1]. The comparison below concerns kernels and specified initial states, not distinct stationary priors.

# 2. Sharp matched-singleton operator diameter

**Theorem 2.** Suppose all coordinates have the same inclusion probability $p$ in both arms. With no restriction on the size of $O$, put $L_s=\max(0,sp-s+1)$ and $U_s=p$. For integer $t\ge1$,

$$\sup_{P,R}\|K_P^t-K_R^t\|_{2\to2}=\max_{2\le s\le n}a^{st}(U_s^t-L_s^t).$$

An empty maximum is zero. The same maximum holds for independently drawn, pre-specified round-dependent schedules with these inclusions. If $p_j,a_j$ vary by round, replace $a^{st}$ by $\prod_j a_j^s$ and powers of the endpoints by products of the round-specific endpoints.

*Proof.* The constant and singleton modes match. For a fixed $S$ of size $s$, the union bound on its complement gives $L_s$ and containment in each singleton gives $U_s$. Both endpoints are feasible. For the upper endpoint include all of $S$ together with probability $p$, or none. For the lower endpoint draw $|O\cap S|$ from adjacent integers with mean $sp$, choosing uniformly within $S$ at each size. Include outside coordinates independently with probability $p$. These constructions meet every singleton constraint. The common diagonal basis makes the norm of the difference the largest absolute eigenvalue discrepancy. Choose a maximizing $S$ and attain its two endpoints in each round. The round-product statement follows from simultaneous diagonalization. $\square$

**Theorem 3 (fixed budget).** Suppose $|O|=b$ almost surely, $0<b<n$, and $p=b/n$. For $s\le b$ put $\ell=\max(0,b-n+s)$ and

$$L_s=\max(0,sp-s+1),\qquad U_s=\frac{sp-\ell}{s-\ell}.$$

For $s>b$, both endpoints are zero. The exact diameter is the formula in Theorem 2 with these endpoints. At $b=0,n$ it is zero.

*Proof.* The integer $J=|O\cap S|$ has support $[\ell,s]$ and mean $sp$. The pointwise inequalities $J\ge \ell+(s-\ell)\mathbf1[J=s]$ and $J\le s-1+\mathbf1[J=s]$ give the endpoints. Mix counts $\ell,s$ for the upper endpoint and adjacent integers around $sp$ for the lower. Conditional on $J$, choose uniform subsets of size $J$ inside $S$ and $b-J$ outside. Inclusion probabilities on both parts equal $p$. Now apply Lemma 1. $\square$

For a fixed reference with inclusion profile $h_s$ depending only on size, the worst distance to it is

$$\max_{s\ge2}a^{st}\max(U_s^t-h_s^t,h_s^t-L_s^t).$$

Independent Bernoulli inclusions give $h_s=p^s$ (random budget); uniform fixed-size sampling gives $h_s=\binom bs/\binom ns$ (zero for $s>b$). With unequal coordinate marginals or restricted permissible subsets, minimize and maximize $\Pr(S\subseteq O)$ by linear programming on schedule probabilities for each $S$. The same norm argument proves exactness; Section 7 supplies a closed formula for arbitrary unequal marginals under a fixed budget and otherwise unrestricted masks; for arbitrary restricted permissible subsets the LP formulation remains the claim.

# 3. Total variation and sharp matched-proper-marginal bounds

For a fixed common teacher $x$, the output density relative to uniform at $y$, after $t$ rounds, is

$$1+\sum_{S\ne\varnothing}\lambda_P(S)^t\chi_S(x\odot y),$$

where $\odot$ is coordinatewise multiplication. Thus for two laws with operator distance $D$, row total variation (TV) is at least $D/2$, by testing the maximizing character. Parseval and Cauchy--Schwarz give the upper bound

$$\min\left(1,\frac12\sqrt{\sum_{s=2}^n\binom ns a^{2st}(U_s^t-L_s^t)^2}\right).$$

Upper bounds extend to arbitrary common initial distributions by convexity; the lower bound does not (stationary initial distribution has zero discrepancy). TV is not the operator norm.

## 3.1 Paired schedules

Take $n=2k$, $k\ge2$, and require one observation per pair. Identify a schedule with $s\in\{0,1\}^k$. Assume two laws $P,R$ have identical marginals on every proper subset of the choices. Then their difference is $\delta(-1)^{\sum s_i}$, after swapping arms if necessary, with $0\le\delta\le1/h$ and $h=2^{k-1}$. This follows by summing out any one coordinate. Write $c_s=\min(P(s),R(s))$ and $u=1-h\delta=\sum c_s$.

**Theorem 4.** For positive integer $t$,

$$\mathrm{TV}(K_P^t(x,\cdot),K_R^t(x,\cdot))\le\frac{a^{kt}}2[(u+\delta)^t-u^t].$$

The bound is attainable at each fixed $\delta,t$ with a common deterministic initial state.

*Proof.* If $a=0$, both laws are uniform after one round and the claim is immediate. Otherwise only full transversals have differing eigenvalues. Write $z_{ij}=x_{ij}y_{ij}$. The density difference divided by $a^{kt}$ is

$$\sum_s(-1)^{\sum s_i}[(c_s+\delta)^t-c_s^t]\prod_i z_{i,s_i}.$$

Separate the baseline $\delta^t\prod_i(z_{i0}-z_{i1})$ and coefficients $f(c_s)=(c_s+\delta)^t-c_s^t-\delta^t\ge0$. The baseline product has expected absolute magnitude one under uniform $y$. Each residual character has absolute magnitude one. Since $f$ is a polynomial with nonnegative coefficients and zero constant term, $\sum f(c_s)\le f(u)$. Taking half the expected absolute difference proves the bound. Concentrate the common mass on $s=0^k$, add $\delta$ on every even schedule in one arm and on every odd schedule in the other. On the support of the baseline its sign agrees with the residual character, so the triangle inequality is exact. $\square$

For $t=1$ all such pairs attain the bound. For $t>1$, maximizing over $\delta$ gives

$$\delta^*=\frac{1-r}{h-(h-1)r},\qquad r=((h-1)/h)^{1/(t-1)}$$

by differentiating the difference of the two powers. At $t=1$ choose $1/h$. When proper marginals are additionally uniform, the schedule laws are $2^{-k}[1+\tau(-1)^{\sum s_i}]$, $|\tau|\le1$. If $\tau\ge\sigma$, put $c=a^k2^{-k}$, $A=[c(1+\tau)]^t-[c(1+\sigma)]^t$, $B=[c(1-\sigma)]^t-[c(1-\tau)]^t$. The difference density is $(A-B)\prod_i(z_{i0}+z_{i1})/2+(A+B)\prod_i(z_{i0}-z_{i1})/2$. The two products have disjoint support and unit mean absolute magnitude. Hence TV is $\max(A,B)/2$, with maximum $[2^{1-k}a^k]^t/2$ at the parity extremes. Uniformity matters: at $k=2,q=1,t=2$, the laws $(2/3,0,0,1/3)$ and $(1/3,1/3,1/3,0)$ have matched nonuniform marginals and TV $1/6>1/8$.

## 3.2 Four meanings, two observations

**Theorem 5.** Under uniform singleton inclusion and fixed budget two on four meanings, the sharp row-TV diameter is $c/2$, where $c=(a^2/2)^t$. This holds even for pre-specified varying schedules in each arm.

*Proof.* Equal weighted degrees imply $P(12)=P(34)=u_1$, $P(13)=P(24)=u_2$, $P(14)=P(23)=u_3$ and $\sum_i u_i=1/2$; subtract the degrees of complementary pairs. Define $F_1=z_1z_2+z_3z_4$, $F_2=z_1z_3+z_2z_4$, $F_3=z_1z_4+z_2z_3$. The pair contribution is in the convex hull of $0,cF_1,cF_2,cF_3$: its coefficients are $a^{2t}\prod_j u_{ij}$ and sum to at most $c$. All vertex differences have expected absolute magnitude at most $c$, since $\mathbb E|F_i|=1$ and $F_i-F_j$ factors into two independent sign differences with expected absolute magnitude one each. Convexity yields the diameter and two distinct repeated perfect matchings attain it. $\square$

For the specific matchings $(12,34)$ versus $(13,24)$ the density difference is $c(z_1-z_4)(z_2-z_3)$. Set $W=0$ unless $z_1\ne z_4$ and $z_2\ne z_3$, and set $W=z_1z_2$ otherwise. On the informative region, each of four points has probability $(1\pm2c z_1z_2)/16$ in the two arms. Outside it the two laws coincide. Therefore $W$ is sufficient, $\Pr(W=0)=3/4$, and conditional positive probabilities on the informative region are $(1\pm2c)/2$. For the midpoint law $m=(P+R)/2$, define $J=\mathbb E_m[((P-R)/(P+R))^2]$ (zero terms at zero mass). The full diagnostic has $J=c^2$; the single parity $z_1z_2$ has $J=c^2/(4-c^2)$ by direct substitution of positive probabilities $(1+c)/2$ versus $1/2$. This is an information ratio, not a universal human power multiplier.

For $L$ independent terminal assignments from the same unknown arm, condition on $N\sim\mathrm{Bin}(L,1/4)$. If $U\sim\mathrm{Bin}(N,(1+2c)/2)$, equal-prior error is $\Pr(U<N/2)+\Pr(U=N/2)/2$, averaged over $N$. This is the exact likelihood-ratio test with known initial assignment and independent chains.

General fixed-budget TV remains open in closed form. At one round and $q=1$, the probability of mismatch set $D$ is $2^{-(n-b)}\Pr(O\cap D=\varnothing)$. The schedule polytope has vertices supported on at most $n$ subsets: the incidence columns span $\mathbb R^n$ for $0<b<n$, and a dependent support permits a feasible nontrivial perturbation in the null direction. A convex objective attains a maximum on vertices; the output is affine in schedule weights, so enumeration of pairs gives the exact one-round diameter. With pre-specified different schedules per round, sequential vertex replacement remains valid, but not generally for a repeated stationary law optimized across multiple rounds.

# 4. Construction-level observations and unseen transfer

Let $p$ be prime, $\vartheta$ uniform on $\mathbb F_p^d$. An observed construction is a row vector $v$ with label $v\vartheta$. A schedule is a matrix $M$ with known rows, independent of teacher. With clean observations $y=M\vartheta$ and posterior sample $\vartheta'$, the increment is uniform on $\ker M$. Define additive characters $\chi_w(\vartheta)=\exp(2\pi i w\vartheta/p)$ for row vectors $w$.

**Theorem 6.** The clean conditional eigenvalue is $\mathbf1[w\in\mathrm{rowspan}(M)]$. Mixing schedules yields $\lambda_w=\Pr(w\in\mathrm{rowspan}(M))$. The fixed-teacher prediction accuracy for $w\vartheta$ at horizon $t$ is $1/p+(1-1/p)\prod_j\lambda_{j,w}$.

*Proof.* The average of a character on a subspace is one if the character annihilates it and zero otherwise (translate by a vector with nontrivial phase). Its annihilator here is the row space. If the target belongs to that space, its increment is zero, else the increment is uniform on $\mathbb F_p$. Across independent rounds a convolution with uniform remains uniform. $\square$

For independent rows and independent additive noise $N_i$, $M\vartheta$ is uniform on the full observation space. Conditional on $y=M\vartheta+N$, the posterior draws independent noise $N'$ of the original law, then a uniform solution to $M\vartheta'=y-N'$. If $w=\sum_i c_iM_i$ (unique coefficients), its eigenvalue is

$$\prod_i|\mathbb E e^{2\pi i c_iN_i/p}|^2,$$

and is zero outside the row space. For binary symmetric noise this is $(2q-1)^{2h}$ for $h$ nonzero coefficients. For dependent rows the product formula generally fails; a syndrome-conditioned posterior-noise calculation is required. The exact law-of-schedules operator distance at horizon $t$ is the maximum over nonzero characters of absolute differences of products of eigenvalues. For $p>2$ noisy prediction accuracy need not be a single eigenvalue; all target characters matter.

## 4.1 Matched exposure counterexample

Take $p=2,d=3$, four exposed forms $a_1=e_1,a_2=e_2,a_3=e_3,a_4=e_1+e_2+e_3$. Arm P chooses $(a_1,a_2)$ or $(a_3,a_4)$ equiprobably, and arm R chooses $(a_1,a_3)$ or $(a_2,a_4)$. Every form has exposure $1/2$ and both budgets equal two. The unseen $w=a_1+a_2$ belongs to both P spans and neither R span; $w'=a_1+a_3$ reverses that. All four exposed forms have common eigenvalue $a/2$, the target eigenvalues are $a^2$ versus zero and vice versa, and the remaining nonzero character $a_2+a_3$ vanishes in both arms. Hence

$$\mathrm{TV}(K_P^t(x,\cdot),K_R^t(x,\cdot))=a^{2t}/2.$$

Indeed the density difference is $a^{2t}(\chi_w-\chi_{w'})$ and the distinct nonzero characters are independent fair signs under uniform. Unseen target accuracy in P is $(1+a^{2t})/2$ and in R is $1/2$. A model with independent labels for each distinct form instead gives chance on both unseen targets. Both generative models give identical likelihood on each two-row training sample (Paper 01). Thus the design separates evidence for a model class from evidence for a target, without claiming that XOR is natural-language syntax.

![Exact predictions for the matched two-form schedules.](figures/transfer.png){width=95%}

An independent reset to the prior with probability $\epsilon$ each generation multiplies all nonconstant eigenvalues by $1-\epsilon$, ensuring irreducibility for positive $\epsilon$. At $q=1,\epsilon=0$ the difference can persist indefinitely through an invariant; this does not contradict common stationarity.

# 5. Repeated observations, empirical interpretation and scope

For independent fair binary coordinates with counts $N_i$ instead of subsets, define $r_j=\mathbb E[\mathbb E(X_i\mid j\text{ noisy observations})^2]$. Conditional on counts the posterior factorizes, and sign symmetry gives $\mathbb E(X_i'\mid X_i,j)=r_jX_i$. Thus $\lambda(S)=\mathbb E\prod_{i\in S}r_{N_i}$. Here $r_0=0$, $r_1=a$ and $r_j$ increases weakly by the conditional-expectation martingale property. With noiseless labels, $r_j=1$ for $j>0$. Matching token counts alone is insufficient even for first-order retention: two tokens, one for each of two meanings, versus two repetitions of a uniformly chosen meaning, have equal expected counts but noiseless singleton retention one versus one-half.

The experiment should use independently randomized chains, a known common teacher and fully specified observation units, compare both independent and fixed-size sampling, and calibrate actual learner noise before choosing horizons. The principal contrast is transient, not evidence for a changed equilibrium. The finite-field result assumes the operations are known or supported by the learner; unrestricted grammar inference, strategic human learning and naturalistic sampling are not derived. Neither the prior nor human behavior was measured here.

# 6. Related work and contribution boundaries

Perfors and Navarro (2014, https://doi.org/10.1111/cogs.12102) show that world-dependent data generation can affect iterated-learning limiting distributions; this is distinct from our matched exogenous masks and common-prior kernel. Griffiths and Kalish [1] established Bayesian iterated learning; the common-prior stationarity and spectral representation are not new general results. Jarvis et al. [2] give exact dynamics for compositional structure in deep linear networks. Rydel [3] is a related spectral compositional-learning preprint; the exact proposition-level comparison remains to be verified. Our row-span criterion is an elementary finite-field estimability result, not a first discovery of rank-dependent generalization. The candidate distinct results are the attainable matched-schedule operator and row-TV bounds, and the explicit matched two-form transmission contrast, with independent Bayesian posterior sampling rather than gradient-flow training. A proof-level search of random-scan resampling, finite-group random walks and coding theory remains necessary before asserting priority. The separate finite-group teacher selection and exploration-floor calculations in the historical notes are preserved as supplements, not used as additional headline discoveries.

**Disclosure and reproducibility.** Extensively AI-assisted mathematical manuscript; no external coauthor, approval, peer review or participant data. The author must review all mathematical and bibliographic claims. Exact check scripts and run logs are in the release; tests cover finite cases and are not substitutes for proofs.

# 7. Sharp unequal-marginal fixed-budget schedules

Let 0<b<n, |O|=b almost surely, and p_i=Pr(i in O), so 0<=p_i<=1 and sum_i p_i=b. For a nonempty target subset S of size s<=b let r=n-s, k=b-s, and list outside marginals u_1<=...<=u_r. The possible containment probability q=Pr(S subset O) is exactly the interval [L,U], where

L=max(0,sum_{i in S} p_i-s+1),

U=min( min_{i in S}p_i, min_{j=k+1,...,r} (j-sum_{l=r-j+1}^r u_l)/(j-k), min_{j=r-k+1,...,r} (sum_{l=1}^j u_l)/(k-r+j) ).

Empty minima are omitted. For s>b the containment probability is zero. For S empty it is one. The degenerate budgets b=0,n are deterministic.

Proof. Partition schedule laws according to the event E={S subset O}. For q in (0,1), let z_j be unconditional inclusion probabilities of outside coordinate j on E. Then sum z_j=kq and max(0,u_j+q-1)<=z_j<=min(q,u_j). On E the inside coordinates have inclusion q, and outside conditional marginals z_j/q belong to the k-hypersimplex. Off E the conditional inside marginals are (p_i-q)/(1-q), and outside marginals (u_j-z_j)/(1-q). They belong to the b-hypersimplex intersected with sum over S <= s-1 exactly when q>=L and q<=min_S p_i, assuming the displayed outside box-and-sum constraints. Both polytopes are convex hulls of the relevant indicator vectors: if an extreme point has two fractional coordinates within one group, perturb them in opposite directions; otherwise there are at most two fractional coordinates, one in each group. Their sum must be integral; if the S bound is tight its integral right side excludes any fractional inside coordinate, and if slack a perturbation across the two groups is possible. Hence no fractional extreme point. The ordinary hypersimplex follows by the same two-coordinate perturbation. Therefore conditional marginals suffice to construct actual schedule distributions. The boundary q=0 or q=1 follows directly by those polytopes or by compactness.

The outside box-and-sum feasibility condition is
sum_j max(0,u_j+q-1)<=kq<=sum_j min(q,u_j).
For the first inequality expand the max over subsets; only subset size j>k produces a nontrivial upper bound, and the worst subset consists of the j largest u's. For the second expand the min over subsets where u is selected; only j>r-k gives an upper bound and the worst subset is the j smallest. This gives U. All possible q satisfy L<=q<=U, and the polytope argument gives sufficiency. Since p is in the hypersimplex, some law exists and the interval is nonempty. QED.

Under Paper 02's uniform independent binary prior, known masks and independent bit noise with a=(2 accuracy-1)^2, the Walsh eigenvalue on S is a^s q. For independently sampled rounds j with possibly different marginal vectors, budgets and noise, compute L_{j,S},U_{j,S} separately. The sharp matched-marginal operator diameter is
max_{|S|>=2} (product_j a_j^|S|) (product_j U_{j,S}-product_j L_{j,S}).
Take the maximizing S and choose endpoint-attaining laws at each round. The constant and singleton modes match; no temporal adaptive dependence is assumed. The result covers arbitrary unequal marginals and fixed observation count without the per-S LP of the previous draft. For all equal p_i the formula reduces to the earlier symmetric endpoint formula.

Independent check: 852 seeded fixtures, 1704 SciPy HiGHS optimizations over actual schedule weights, n=2..7, including degenerate marginal vectors; max absolute numerical discrepancy 3.3306690738754696e-16. Formula evaluated with exact rational arithmetic; LP cross-check floating point. The proof is analytical, not yet mechanized. General correlated linear-observation noise uses the RC109 syndrome formula; the product-mask theorem here does not extend to arbitrary correlated noise without further constraints.

Prior work: Rafferty, Griffiths & Klein (2014), DOI 10.1111/cogs.12112, already analyze convergence under parameter dropping, including nonuniform dropping in section 5.1.4 and Appendix A.4. Our comparison fixes individual marginals and varies their joint law; it targets transient operator differences, not a new convergence theory. Griffiths & Kalish (2007) establish posterior-sampling invariant-prior dynamics. Rafferty, Griffiths & Ettlinger (2013), DOI 10.1016/j.cognition.2013.05.003, warn that learnability alone does not establish a cultural universal. No claim of independent first priority.

# 8. Exogenous temporal coupling

## B. Temporal dependence of observations (Paper 02)

Let T rounds have exogenously drawn (possibly dependent) masks O_j, independent of initial assignment and independent forward/posterior noise across rounds conditional on the mask sequence. The learner in each round conditions on its own observed mask and uses the specified fair product prior and posterior resampling. Conditional on the entire sequence, the transition kernels commute and are diagonal in the Walsh basis. For a nonempty target S the averaged eigenvalue is exactly A_S Pr(S subset O_j for all j), with A_S=product_j a_j^|S|. It is not in general the product of the one-round averaged eigenvalues.

If each one-round mask law is fixed and only temporal coupling is free, write q_j=Pr(S subset O_j) for that law. The exact possible joint-containment interval is [max(0,sum q_j-(T-1)),min_j q_j]. Necessity is the union bound and containment. For sufficiency choose event indicators by a common uniform variable: nested intervals attain the upper endpoint, consecutive complement arcs on a circle cover min(1,sum(1-q_j)) and attain the lower. Draw each mask conditional on its own event indicator according to its prescribed marginal mask law; the law of each O_j is preserved. Endpoints q_j=0,1 are deterministic and require no conditioning on null events. Mixtures realize intermediate joint probabilities.

If instead only each round's singleton marginals and budget are fixed, use RC111 sharp endpoints L_j(S), U_j(S). The same proof gives lower max(0,sum L_j(S)-(T-1)) and upper min_j U_j(S), attained by first picking endpoint mask laws then coupling. Sharp operator diameter between any two allowed schedule laws equals the maximum over nonempty S of A_S times the difference of these endpoints. Unlike the independent-round result, singleton modes must be included. If full round-wise mask laws match, use q_j in both endpoints instead. Proof uses common diagonal basis and constructs extremizers for a maximizing S; no claim that every mode can be extremized simultaneously. For one coordinate and two rounds, inclusion 1/2 in both, shared masks retain a^2/2, disjoint masks retain 0, independent masks a^2/4. The distinction matters for transmission experiment randomization. This is a sharp extension using classical Frechet bounds, not a novel general probability inequality.

# 9. Correlated finite-field measurements

## 4. General correlated-noise syndrome spectrum (Paper 02)

Let X uniform on F_p^n, A linear into F_p^m (arbitrary rank), E independent with any noise mass w on F_p^m, Y=AX+E. Given Y, sample X' from its true posterior. Let V=im A, C=E+V the observed syndrome (coset), and w_C=P(E∈C). For w_C>0 define w(e|C)=w(e)/w_C on C. Conditional on the original X and its syndrome, E has this distribution. Conditional on Y, the learner can equivalently draw independent E' with the same conditional law and then draw uniformly from {x':Ax'=Y−E'}. Indeed each e'∈C has exactly |ker A| preimages, and Bayes' formula under the uniform prior gives those equal posterior weights. Thus X'−X, conditional on E,E', is uniform on the affine fiber {z:Az=E−E'}. The law of this increment does not depend on X.

For an additive character χ_ℓ(x)=exp(2πiℓ·x/p), if ℓ∉row(A), the character is nontrivial on ker A, and the average on every fiber is zero (translate by a kernel element with nonunit character). If ℓ∈row(A), choose v with Aᵀv=ℓ. Then the eigenvalue is exactly

    λ_A(ℓ) = Σ_{C:w_C>0} w_C | E[ exp(2πi v·E/p) | E∈C ] |².

The formula is independent of the chosen representative v: two representatives differ by a functional annihilating V, whose phase is constant on a coset and disappears under squared modulus. This proves positivity and ≤1; noiseless recovers the row-space indicator. For independent masks A with known identity, average these eigenvalues with the mask law. For independent rounds with different known matrix/noise laws, multiply the eigenvalues. All kernels diagonalize in the same full character basis by translation invariance. Orthogonality: for ℓ≠k pick z with (ℓ−k)·z≠0; translating the sum of χ_{ℓ−k} multiplies it by a nonunit phase, so the sum vanishes. There are exactly p^n characters in the p^n-dimensional complex function space, hence they form a complete orthonormal basis. The real/complex L² operator norm of a difference of these self-adjoint operators is max absolute eigenvalue discrepancy; this completes the model derivation for arbitrary rank and noise, not the optimization of all constrained schedules. TV bounds follow from the inverse expansion and Cauchy–Schwarz as in Paper 02; sharp paired-schedule formulas require their additional constraints.

For full row rank the syndrome is trivial, giving |E χ_v(E)|². If noise coordinates are independent this factors; for dependent rows the product formula is false in general even with independent coordinate errors, due to conditioning on syndrome. Example two repeated observations of a fair bit, each with accuracy 3/4: shared errors give eigenvalue 1/4, independent errors 2/5, mutually exclusive errors with probabilities (1/2,1/4,1/4,0) give 1/2. Same marginal accuracy, different collective transmission. `syndrome.py` independently computes the original posterior kernel, constructs the syndrome-pair increment law and verifies the predicted eigenvalues for all binary matrices up to 3×3 and ternary matrices up to 2×2, with two noise fixtures per matrix. For ternary roots of unity the exact squared modulus is computed rationally (no numerical complex arithmetic). Results: 784 matrices, 1568 fixtures, 11764 eigenvalue comparisons. The full finite-field Bayes-to-spectrum bridge above is an analytical proof. `Formal/WalshBasis.lean` contains candidates for actual binary Walsh orthogonality/inversion/Parseval, real-character cancellation and syndrome-square calculation; finite-field row-space duality and actual posterior fiber decomposition remain unmechanized. Do not equate exact tests with formal verification.

## 6. Sharp effect of correlated repeated measurements (analytical corollary)

In the repeated-bit case with r reports, suppose every marginal error probability equals e∈[0,1/2], and the common noise law is known to the learner. The eigenvalue λ of the nonconstant mode is the squared posterior mean averaged over reports (RC102 bilinear identity). Revealing one report is a garbling, so λ≥(1−2e)^2; shared errors attain it. For r=1 equality is forced. For r=2 write w00=1−2e+c, w01=w10=e−c, w11=c, with c∈[0,e]. The two syndrome orbits are complementary pairs. The exact formula is λ=(1−2e)^2/(1−2e+2c), interpreting an absent syndrome as zero contribution; when e=1/2 all such symmetric laws have λ=0. Thus the sharp upper bound for r=2 is 1−2e, attained at c=0. For r≥3, λ=1 is attainable: choose the first three errors from {000,011,101,110}, assigning probability 1−3e/2 to 000 and e/2 to each other pattern, then replicate the first error for any remaining coordinates. All marginals equal e; complementary error patterns have opposite parity on the first three coordinates, so the two teacher-state likelihood supports are disjoint. The learner recovers the bit perfectly. The range between endpoints is attained by continuous mixtures of the extreme noise laws (the expression for λ extends continuously through zero-probability syndromes, since each contribution is bounded by its total mass). Hence exact ranges [(1−2e)^2,1−2e] for r=2 and [(1−2e)^2,1] for r≥3. This is a coding-theoretic contrast under deliberately correlated noise, not evidence that human errors are of that form or a new discovery of parity error correction.

# 10. Empirical readiness and competing mechanisms

The [experimental engineering note](rc118/EXPERIMENTAL_ENGINEERING.md) specifies a signed contrast of two Walsh modes across independent chains, exact variance under the ideal observer, and power sensitivity to noise and horizon. At observation flip rate .10, the normal approximation gives 184 independent chains per arm for a one-step benchmark but 4458 for two steps. These are mathematical planning numbers, not data. Calibrate prior, noise, response behavior and participant heterogeneity before confirmation; compare posterior, MAP, tempered and memory-based alternatives. Existing morphological corpora do not identify generational transition kernels or learning channels. Earlier morphology, MAP, noisy stationary and related diagnostics remain in [archival Paper 02](PAPER_02.md); they are not evidence of human transmission under the present model. Rafferty, Griffiths & Klein (2014), DOI 10.1111/cogs.12112 already give convergence and parameter-dropping results. The exact matched-marginal extremization and exogenous temporal coupling are narrower candidate contributions; classical Fréchet inequalities are not new. See [priority update](rc118/PRIORITY_UPDATE.md). Full general mechanization is incomplete.

# References

1. Griffiths, T. L., & Kalish, M. L. (2007). Language evolution by iterated learning with Bayesian agents. *Cognitive Science*, 31, 441–480. [DOI](https://doi.org/10.1080/15326900701326576)
2. Jarvis, D., Klein, R., Rosman, B., & Saxe, A. M. (2026). Compositionality and systematicity emerge from iterated learning in deep linear networks. *PNAS*, 123, e2509739123. [DOI](https://doi.org/10.1073/pnas.2509739123)
3. Rydel, H. (2026). A Spectral Theory of Compositional Learning. Preprint. [arXiv](https://arxiv.org/abs/2609.33708)
4. Kirby et al. (2015). Compression and communication in the cultural evolution of linguistic structure. *Cognition*. [Article](https://www.sciencedirect.com/science/article/pii/S0010027715000815)
5. Saldana et al. (2019). Compositional Hierarchical Structure Evolves through Cultural Transmission. *Journal of Language Evolution*. [Article](https://academic.oup.com/jole/article/4/2/83/5499169)

6. Kirby, Dowman & Griffiths (2007). Innateness and culture in the evolution of language. https://doi.org/10.1073/pnas.0608222104
7. Dyer, Greenhill & Ullrich (2014). Structure and eigenvalues of heat-bath Markov chains. https://doi.org/10.1016/j.laa.2014.04.018
8. O’Donnell (2014). Analysis of Boolean Functions, §2.4. Cambridge University Press.

## Formal verification status — RC167

RC140 actual image multiplier passed individual audit; RC149 syndrome grouping and all other original modules passed the full RC161 build and axiom audit. All thirteen RC162 prime-field row-space and Fourier inversion declarations passed the individual axiom audit in run 49777441175, rather than restricting the claim to binary fields. The [RC165 constructive endpoint algorithm](rc165/CONSTRUCTIVE_ATTAINMENT.md) replaces the extreme-point existence argument and verified 1,008 actual distributions using exact rational arithmetic. The general schedule proof remains analytical; no scientific priority is asserted.

See the [current review gate](rc166/CURRENT_REVIEW_GATE.md) and [bounded priority screen](rc164/VERIFICATION_AND_PRIORITY.md). Candidate declarations are not verified until exact compilation and axiom checks pass.

Fixed baseline RC161: [all 397 main and 8 bridge declarations audited](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49775167951). All six exact-commit workflows passed. Extended mathematical claims must be assessed separately.

**Frozen-library verification update (RC174):** the exact RC172 build passed all 449 main declarations and 8 RC101 bridges, including every RC166 actual-unit theorem. See [final certificate](rc174/FINAL_LEAN_CERTIFICATE.md). This certifies the encoded library, not the remaining analytical extensions, priority or empirical linguistic conclusions.

**RC175 review scope:** see [claim-to-proof mapping and analytical bridges](rc175/CLAIM_SCOPE.md), [short review targets](rc175/REVIEW_BRIEFS.md), and [bounded literature comparison](rc176/PRIORITY_COMPARISON.md). The exact frozen Lean certificate remains unchanged. This draft is for independent critique, not an announcement of priority or a complete theory of language evolution.

## RC179 — external criticism and narrowed interpretation
See [response and proofs](rc179/RESPONSE_AND_PROOFS.md), [four-scene example in Polish](rc179/REVIEW_NOTE_PL.md), and [experimental designs](rc179/EXPERIMENTS.md). New exact computations and analytical arguments are separate from the frozen Lean certificate; neither novelty nor human explanation has been established. The quantifier acquisition and decision architecture claims must not be conflated.

## RC185 release scope
[Current release gate and closest literature](rc185/RELEASE_GATE.md). RC179–185 provides conditional analytical extensions, not new Lean certificates or independent empirical verification. No general historical emergence or priority claim.

## Current review scope (RC198)
The [476+8 frozen certificate](rc193/FINAL_CERTIFICATE.md) supersedes earlier library counts; the RC191 additions concern Paper 01, not new certification of every analytical transmission claim. [RC189 paradigm pilot](rc189/PARADIGM_PILOT.md) is a proposal separating known-relation reconstruction from unknown shared-class discovery. Neither its benchmarks nor the Paper 01 acquisition demonstrator constitute evidence for population transmission or historical stationarity. Independent proof-level review and priority remain open.
