---
title: "Matched exposure and transient transmission of meaning"
subtitle: "Sharp spectral bounds and a controlled compositional transfer experiment"
author: "Konrad Spyrka"
date: "16 December 2026 | RC104 | Draft for critical review"
---

# Abstract

In Bayesian iterated learning, matching the probability of observing each individual meaning does not generally match the transient distribution of reconstructed languages. For independent fair binary labels and posterior-sampling learners, we characterize the exact worst-case $L^2$ operator distance between schedules with matched singleton inclusions, including fixed observation budgets. We also obtain sharp total-variation bounds for paired schedules matching every proper marginal and for four meanings with two observations. Extending the observation unit to a linear construction over a finite field gives an exact spectrum controlled by row-span inclusion. A four-form experiment preserves every form's marginal exposure while producing opposite predictions for unseen compositions. The shared prior remains stationary; the results concern transient trajectories, not a proof of cultural or historical language emergence.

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

Independent Bernoulli inclusions give $h_s=p^s$ (random budget); uniform fixed-size sampling gives $h_s=\binom bs/\binom ns$ (zero for $s>b$). With unequal coordinate marginals or restricted permissible subsets, minimize and maximize $\Pr(S\subseteq O)$ by linear programming on schedule probabilities for each $S$. The same norm argument proves exactness; a closed formula is not claimed in that generality.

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

Griffiths and Kalish [1] established Bayesian iterated learning; the common-prior stationarity and spectral representation are not new general results. Jarvis et al. [2] give exact dynamics for compositional structure in deep linear networks. Rydel [3] is a related spectral compositional-learning preprint; the exact proposition-level comparison remains to be verified. Our row-span criterion is an elementary finite-field estimability result, not a first discovery of rank-dependent generalization. The candidate distinct results are the attainable matched-schedule operator and row-TV bounds, and the explicit matched two-form transmission contrast, with independent Bayesian posterior sampling rather than gradient-flow training. A proof-level search of random-scan resampling, finite-group random walks and coding theory remains necessary before asserting priority. The separate finite-group teacher selection and exploration-floor calculations in the historical notes are preserved as supplements, not used as additional headline discoveries.

**Disclosure and reproducibility.** Extensively AI-assisted mathematical manuscript; no external coauthor, approval, peer review or participant data. The author must review all mathematical and bibliographic claims. Exact check scripts and run logs are in the release; tests cover finite cases and are not substitutes for proofs.

# RC94 supplement: Gibbs comparison and a morphological application

Noiseless subset observation is exactly random-block heat-bath dynamics. With independent binary coordinates, even noisy posterior sampling is a mixture of heat-bath kernels: retain each observed coordinate independently with probability $r_i=\mathrm{Var}(\mathbb E[X_i\mid Y_i])/\mathrm{Var}(X_i)$ and refresh the rest. The gap is $1-\max_i p_i r_i$, so matched singleton exposure need not change the gap despite changing transient laws. For unequal marginals and no fixed budget the sharp inclusion endpoints for each subset are $\max(0,\sum p_i-|S|+1)$ and $\min p_i$. See [RC94 transmission supplement](TRANSMISSION_AND_MAP.md) for proof, prior work and scope.

A two-by-three artificial inflectional paradigm gives matched full training sets with a three-edge path to an unseen target in one arm and disconnected endpoints in the other. At independent flip accuracy $q$, single-learner optimal target prediction is $(1+(2q-1)^3)/2$ versus $1/2$; posterior-sampling agreement after $t$ generations is $(1+(2q-1)^{6t})/2$ versus $1/2$. This is a restricted algebraic model motivated by the established paradigm cell filling problem, not an account of actual English inflection.

With MAP rather than posterior sampling, a two-by-four additive-paradigm model admits different stationary class frequencies at matched exposure and identical priors. For regular prior mass $1/5$ and $q=.9$, the cycle schedule gives regular class probability $497/866$ and the forest schedule gives one; posterior sampling gives $1/5$ in both ergodic chains. The structured class and per-language prior advantage are assumed, not derived. This example does not invalidate Griffiths--Kalish, whose MAP amplification result is a precedent. Full proofs, conditions, and exact enumeration are in the supplement.

# RC95: heat-bath comparison, generalized MAP and corpus motivation

The product-prior transmission kernel is exactly a random-block heat-bath kernel, with independent noise equivalent to thinning retained coordinates. Gibbs sampling and invariant-prior iterated learning are established; see Griffiths and Kalish (2007), Dyer, Greenhill and Ullrich ([2014](https://doi.org/10.1016/j.laa.2014.04.018)), He et al. ([2016](https://pmc.ncbi.nlm.nih.gov/articles/PMC5361064/)), and Mitliagkas and Mackey ([2017](https://proceedings.mlr.press/v70/mitliagkas17a.html)). Our narrower candidate contribution is the exact comparison between matched-exposure transient operators, not heat-bath positivity, scan-order dependence or stationarity. Literature review remains nonexhaustive.

Generalized MAP theorem: let a 2 by 2k binary paradigm be regular if the row difference is constant across columns. With k>=2 disjoint rectangles, equal four-cell marginal exposure under rectangle and acyclic schedules, and regular-to-irregular individual hypothesis weight ratio R between 1 and q/(1-q), set zeta=[1-(2q-1)^4]/2. The rectangle schedule has stationary regular-class mass

$$p_A=\frac{k-1+2\zeta}{k-1+2(k+1)\zeta},$$

and the acyclic schedule selects regular tables with probability one. At the boundary R=q/(1-q), uniform tie breaking selects a regular completion on odd data with probability 1/(1+2^(2k-4)). The full proof, class recurrence, tie cases, invariant-prior contrast and scope are in [MATHEMATICS](MATHEMATICS.md). No claim that a regular hypothesis class arises without assumptions.

An exploratory static completion study on [German](https://github.com/unimorph/deu) and [Polish](https://github.com/unimorph/pol) UniMorph records uses first 60,000 lines per language and 4,620/2,181 eligible complete groups, respectively. Test lemmas are withheld by normalized-lemma hash. Two matched-marginal schedules observe the same two-cell budget and differ only in combinations. The independent evidence model improves from 90.69% to 97.69% in German, and from 96.19% to 96.49% in Polish. The German rule-based competitor performs best (98.90% under the second schedule); joint count prediction is weaker in German. This supports the practical importance of cue combinations but not a uniquely new learning mechanism. Syncretism, redundancy, convenience sampling and static prediction limit interpretation. These are not data on generations or human MAP learning. See [empirical report](EMPIRICAL_REPORT.md) for exact methods and results.

# RC96 — general noisy MAP and posterior-temperature sign theorem

For an arbitrary binary linear regularity class, [RC96 mathematics A](MATHEMATICS_RC96.md) gives the exact quotient MAP kernel at all R>1, including ties, unique stationary law and complete regularization iff R>r^D (largest projected covering radius). Matched-marginal reset mixtures yield monotone stationary regularity. In RC96 D, full powered-posterior sampling in noisy symmetric binary-class channels has a strict direction of departure from the uninformative powered prior: above for β<1, equal at β=1, below for β>1. A four-coordinate fixed-budget example realizes this at identical marginals, and the general code formula covers finite temperature. See also RC96 E for the acquisition/transmission bridge. The exponentiated posterior was already used by Kirby, Dowman & Griffiths (2007), doi:10.1073/pnas.0608222104, with a constant-or-zero likelihood stationarity theorem; their work and Griffiths & Kalish's noisy two-language model are essential precedents. The candidate new result is the noisy sign criterion plus equal-exposure realization, not the powered learner itself. Full-source morphology sensitivity on 16,472 German/6,586 Polish complete groups shows +4.74/+0.08 pp for the direct-transform predictor; German rule 98.97% in B. Effects are compatible with ordinary cue redundancy, not evidence for a specific learning temperature. [RC96 empirical report](EMPIRICAL_RC96.md).

# RC97 — general MAP threshold and a symmetry limitation

For any finite hypothesis space $H$, nonempty proper regular set $C$, and full-support finite observation channel, let $M_C(y)$ and $M_I(y)$ be the largest observation likelihood in the regular and irregular sets. With individual prior weights $R>1$ and $1$, uniform MAP ties give a unique stationary law and complete regularization exactly when

$$R>\max_y M_I(y)/M_C(y).$$

The proof uses the common reachable set of MAP maximizers; for independent bit flips it yields the projected covering-radius condition even for nonlinear $C$. Quotient formulas and monotonicity derived for linear classes are not claimed for arbitrary $C$.

For a symmetric paired-output orbit let $a$ be effective learner prior odds, $L$ the true likelihood ratio and $s$ the learner's effective likelihood ratio. With $t=a/(a+1)$, $u=P(C'\mid C)$ and $v=P(C'\mid I)$, the exact stationary drift at $t$ is

$$v-t+t(u-v)=\frac{a(a-1)(s-1)(L-s)}{(L+1)(a+1)(a+s)(as+1)}.$$

This identifies the sign with likelihood distortion in the stated symmetric setting, and distinguishes powering class likelihoods from aggregating powered hypothesis likelihoods. Symmetry cannot be dropped: the explicit asymmetric binary-channel example in [RC97 mathematics](MATHEMATICS_RC97.md) has $R=2$, $\beta=2$ and stationary favored mass $3172/3953>4/5$, the opposite of the symmetric prediction. The result is a scope restriction as well as an extension. Human calibration and model discrimination remain prospective.

# RC99 — narrowed priority statement

Kirby, Dowman and Griffiths (2007), Methods equations 6–10, already used exponentiated-posterior learners and derived powered-prior stationarity under constant-or-zero likelihoods; their discussion explicitly excludes the usual noisy mapping model from this condition. Our candidate contribution is the signed deviation for the stated noisy symmetric binary channel (D3), its matched-mask realization (D2), and the corresponding symmetry limitation. Neither posterior powering nor the standard Walsh noise spectrum is new. See [RC99 priority audit](PRIORITY_RC99.md) for precise comparisons, [proof audit](RC99_PROOF_AUDIT.md) for scrutiny and exact tests. No global priority or independent review is claimed.

# References

1. Griffiths, T. L., & Kalish, M. L. (2007). Language evolution by iterated learning with Bayesian agents. *Cognitive Science*, 31, 441–480. [DOI](https://doi.org/10.1080/15326900701326576)
2. Jarvis, D., Klein, R., Rosman, B., & Saxe, A. M. (2026). Compositionality and systematicity emerge from iterated learning in deep linear networks. *PNAS*, 123, e2509739123. [DOI](https://doi.org/10.1073/pnas.2509739123)
3. Rydel, H. (2026). A Spectral Theory of Compositional Learning. Preprint. [arXiv](https://arxiv.org/abs/2609.33708)
4. Kirby et al. (2015). Compression and communication in the cultural evolution of linguistic structure. *Cognition*. [Article](https://www.sciencedirect.com/science/article/pii/S0010027715000815)
5. Saldana et al. (2019). Compositional Hierarchical Structure Evolves through Cultural Transmission. *Journal of Language Evolution*. [Article](https://academic.oup.com/jole/article/4/2/83/5499169)

6. Kirby, Dowman & Griffiths (2007). Innateness and culture in the evolution of language. https://doi.org/10.1073/pnas.0608222104
7. Dyer, Greenhill & Ullrich (2014). Structure and eigenvalues of heat-bath Markov chains. https://doi.org/10.1016/j.laa.2014.04.018
8. O’Donnell (2014). Analysis of Boolean Functions, §2.4. Cambridge University Press.

# RC100 empirical uncertainty

All full-corpus all-stratum mask counts from RC96 were reproduced on pinned sources. Conditional paired suffix-5 cluster bootstrap (4,000 draws) yields German cue-transform B−A +4.738 pp, nominal interval [4.248,5.273]; Polish +0.084 pp, [−0.045,0.212]. The German grammar rule outperforms cue-transform under B by +0.428 pp [0.050,0.818] and itself shows a larger schedule contrast. The clusters are proxy families, not validated independent lexical families, and the intervals omit retraining/model-development uncertainty. These results remain compatible with ordinary cue availability and syncretism; they do not distinguish posterior sampling from MAP or establish cultural transmission. See [RC100 empirical report](EMPIRICAL_RC100.md).

# RC102 — explicit finite stationary construction and semantic lift

The full-support finite MAP channel in RC97A has a unique stationary law without assuming it exists: choose $\epsilon=\min_i L(y_0|i)>0$ and $r(j)=T(j|y_0)$, so $K(i,j)\ge\epsilon r(j)$. For $\epsilon<1$ the residual row kernel $J=(K-\epsilon r)/(1-\epsilon)$ is stochastic; the convergent mixture $p=\epsilon\sum_{k\ge0}(1-\epsilon)^k rJ^k$ is stationary, and zero-mass signed differences contract in L1 by at most $1-\epsilon$. For $\epsilon=1$ all rows equal $r$. This supplies existence and uniqueness in the mathematical proof, using the classical Doeblin minorization argument. It does not assert formalization of the infinite series. The semantic-lift example in [RC102](rc102/RESEARCH_RC102.md) changes the binary meaning-transition eigenvalue from $5/36$ to $11/36$ under equal task utility and matched known-label experiments. This is not a claim about unrestricted cultural dynamics; posterior sampling and prior are assumptions.

### RC102 empirical sensitivity
Fresh morphology refits under 36 alternative group splits show German B−A .04092–.11383 for the transform learner, .05136–.14449 for an ordinary grammatical rule, and Polish −.00509–.00152. The Polish sign depends on grouping and the German effect is not unique to the learning mechanism. See `rc102/EMPIRICAL_RETRAIN.md`.

## RC103 review addendum — dependent categorical cells

For two paradigm cells with known finite joint prior, noiseless observation, independent schedule and posterior sampling, normalized lag-one retention of a centered nonconstant feature of the first cell is p+(q−c)η², where p,q are marginal exposure, c their joint exposure, and η² is the explained fraction of variance conditional on the second cell. At fixed marginals the sharp range length is [min(p,q)−max(0,p+q−1)]η². This is a classical conditional-expectation operator application, not novelty for heat-bath sampling. Learning a dependency is distinct from exploiting a known one. See rc103/RESEARCH_RC103.md A for proof, competing modes, antecedents and limits, and rc103/EMPIRICAL_EXTERNAL.md for independent running-text diagnostics (not transmission tests).

# RC104 — discovering versus using paradigm dependencies

A fair hidden class H controls the correlation ±ρ of two individually fair binary forms. With joint inclusion c, posterior class transmission has nonconstant eigenvalue cρ² and t-step return [1+(cρ²)^t]/2. In contrast, with the dependence known, RC103's target-feature correlation is p+(q−c)ρ². The opposite overlap effects arise for different hidden states and estimands. These are separate experimental arms, not opposing predictions for the same learner. This responds to the need to distinguish evidence for a dependency from evidence about a form once the dependency is known. See [RC104](rc104/RESEARCH_RC104.md) §B. No new human data; the model uses familiar Bayesian calculations.

## RC105 matched posterior coupling

See [RC105 §B](rc105/RESEARCH_RC105.md) for the exact equal-strength two-label kernel eigenvalue θ²d and all-horizon return extrema under a fixed joint label law. This is a two-label result, not a general spectral theorem.

RC105 additionally derives the closed sharp [unequal-marginal fixed-budget containment interval](rc105/UNEQUAL_EXPOSURE_RC105.md), yielding the exact operator diameter with arbitrary matched singleton frequencies; written proof and constructive exact tests, not yet full formalization.

## RC106 assumption boundaries
For independent biased binary features with arbitrary independent coordinate channels the eigenvalues are weighted products of explained-variance factors. For fair signs and correlated noise replace these products by squared conditional noise parity moments. Informative masks invalidate the original exogenous-schedule formula even at identical full mask distributions. Quantified perturbation bounds for matched and approximate learners: [RC106](rc106/ROBUSTNESS_RC106.md), §§3–4.

## RC107 formal verification update
The compact-simplex stationary-law proof under positive common minorization, finite-group noise-character identities, and single-orbit denominator/sign results are distinguished from the full arbitrary-marginal schedule, quotient, Walsh basis and powered-symmetric-channel derivations. See [exact coverage](rc107/FORMAL_CLOSURE.md), [CI evidence](VERIFICATION_RC107.md) and [priority boundaries](rc107/PRIORITY_RC107.md). No new empirical observations.

## RC108 — link to task-induced identifiability

The new [task-action frontier](rc108/THEOREMS_RC108.md) constrains the one-shot experiment that feeds posterior-sampling transmission. The information floor is a TV statement, not an equality for arbitrary posterior kernel eigenvalues; it does not replace the spectral theory. The independent-copy amplification is a MAP acquisition statement and must not be interpreted as a human iterated-learning result. See the [formal scope](rc108/FORMAL_SCOPE_RC108.md) for residual general spectral and coding obligations.

## RC109 — syndrome-conditioned noise spectrum

For an arbitrary linear measurement map A over a finite field and independent additive noise with potentially correlated coordinates, the uniform-prior posterior kernel is a convolution. Modes outside row(A) vanish; for a mode Aᵀv the eigenvalue is the average, over noise cosets C modulo im(A), of the squared modulus of its conditional character moment. This corrects the unconditional product formula for dependent measurement rows. The [full derivation](rc109/THEOREMS_RC109.md) includes representative independence and exact tests of 784 matrices in GF(2) and GF(3). A repeated-bit example with identical 75% per-report accuracy gives eigenvalues 1/4, 2/5 and 1/2. For three or more suitably correlated reports even perfect recovery is possible; the parity construction is classical and is not a new coding theorem. No new human data. The full finite-field Bayes-to-spectrum bridge is analytic; inspect the RC109 Lean evidence for the precisely encoded Walsh and character results.


## RC111–RC115 extension

RC111–115: the actual uniform-prior Bayes kernel is translation invariant for arbitrary finite abelian group homomorphisms with independent additive noise. The syndrome-character formula extends beyond prime fields; the binary shared-experiment bridge bounds retention by TV squared and TV. Full proof, precise assumptions, remaining formal obligations: [RC111–RC115 supplement](rc115/THEOREMS_RC111_115.md). No independent priority or new human evidence.
