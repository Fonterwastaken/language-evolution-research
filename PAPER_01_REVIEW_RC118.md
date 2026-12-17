---
title: "Matched known-meaning experiments and the identification of unknown meanings"
author: "Konrad Spyrka"
date: "16 December 2026"
status: "RC118 consolidated review candidate; extensive AI assistance; not independently reviewed"
---

# Abstract

Individual predictive informativeness does not determine the identification of an unknown meaning. We construct channels preserving each known-label binary experiment while changing candidate indistinguishability, prove sharp independent-label feasibility and a universal cut-profile realization threshold, characterize dependent-label small-signal feasibility, and obtain sharp one-sample multiway success bounds under equidistant pair profiles. A controlled artificial-quantifier intervention uses two true count-based rules on a common restrictor. Secondary response prediction on public human data is reported separately; it does not identify the proposed causal channel mechanism.

**Scope.** Mathematical claims are conditional on their explicit model. No new human participants have been recruited; secondary analyses and proposed experiments are identified separately. See [review gate](rc118/REVIEW_GATE.md) for precise verification and remaining obligations.


# 1. Two different statistical experiments

Let $X=(X_1,\ldots,X_N)$ be a random vector of fair signs, and let $Z$ be produced by a common channel given $X$. Candidate $i$ has label $Y_i=X_i$. The known-meaning experiment predicts $Y_i$ from $Z$. The unknown-meaning experiment observes independent pairs $(Z,Y_i)$ and infers the fixed index $i$. The former has binary state space; the latter has $N$ hypotheses. Equivalence of the former experiments need not imply equivalence of the latter. We require each former experiment to be Blackwell equivalent [1] to a binary symmetric channel (BSC) of correlation $\theta\in(0,1]$, i.e. accuracy $A=(1+\theta)/2$. Equivalence means simulation by stochastic postprocessing in both directions. A partition $\mathcal P$ of $\{1,\ldots,N\}$ specifies equality of the joint laws of $(Z,Y_i)$ exactly within its blocks.

# 2. Sharp independent-label feasibility

**Theorem 1.** If the signs are independent, and the largest block has size $m$, the partition is feasible at positive signal if and only if

$$0<\theta\le c_m:=\frac{\binom{m-1}{\lfloor(m-1)/2\rfloor}}{2^{m-1}}.$$

Equivalently $A\le 1/2+c_m/2$. No restriction on the cue alphabet is needed for necessity. A common alphabet of $N$ bits suffices for attainment.

*Proof.* Inside a block of size $m$, the conditional means $\mathbb E[X_i\mid Z]$ coincide; denote their common value by $f(Z)$. By binary Bayes classification and Blackwell equivalence, $\mathbb E|f|=\theta$. Conditional Jensen yields

$$m\theta=\mathbb E\left|\mathbb E\left[\sum_{i\in B}X_i\mid Z\right]\right|\le \mathbb E\left|\sum_{i\in B}X_i\right|.$$

The right side equals $m c_m$. Indeed, let $M$ be the majority sign with fair randomized ties. By exchangeability $\mathbb E[X_iM]=\mathbb E|\sum X_i|/m$. Conditional on the other $m-1$ signs, this expectation equals 1 when their sum is zero, $1/2$ when it is $\pm1$, and zero otherwise. Counting gives $c_m$. This sequence is nonincreasing ($c_{2r}=c_{2r+1}$ and $c_{2r+2}/c_{2r+1}=(2r+1)/(2r+2)$).

For attainment, in each block $B_j$ independently produce its majority sign, then flip it with probability $(1-\theta/c_{|B_j|})/2$. The resulting cues are independent fair signs $Z_j$, with $\mathbb E[X_i Z_j]=\theta$ for $i\in B_j$. Pad with independent fair bits to a total of $N$. The full joint law is

$$\Pr(Z=z,Y_i=y)=2^{-N-1}(1+\theta y z_j),\quad i\in B_j.$$

Projection onto the $j$th cue and independent padding give the two garblings. Joint laws agree within blocks and differ across blocks since $\theta>0$. $\square$

At $\theta=0$ the prediction experiment is uninformative; all candidates become observationally identical. The bound is a classical majority-encoding bound [2]. The candidate contribution is its use in a common experiment realizing arbitrary partitions, rather than a new majority inequality.

# 3. Dependent labels: exact small-signal criterion

For general fair $X$ of finite support let $\Sigma=\mathbb E[XX^\top]$. Define $V$ as the set of sign vectors in the range of $\Sigma$ that are constant inside each requested block.

**Theorem 2.** A positive signal is feasible exactly when $V\ne\varnothing$ and every cross-block pair $i,j$ is separated by some $v\in V$ (that is, $v_i\ne v_j$). When feasible, a sufficient interval of signals is

$$0<\theta\le \left(\max_{v\in V,\ x\in\mathrm{supp}(X)}|v^\top\Sigma^+x|\right)^{-1},$$

where $\Sigma^+$ is the Moore--Penrose inverse. The upper endpoint here is sufficient, not generally the largest feasible signal.

*Proof.* Under mutual Blackwell garbling, the scalar posterior mean has the same distribution as in the BSC: each garbling makes one posterior mean a conditional expectation of the other, so equality of their second moments forces zero conditional variance. Consequently $\mathbb E[X\mid Z]/\theta$ is a sign vector almost surely. For any $a\in\ker\Sigma$, $\mathbb E(a^\top X)^2=0$, so $a^\top\mathbb E[X\mid Z]=0$. The posterior sign belongs to $\mathrm{range}(\Sigma)$. Equality of joint laws is equivalent to equality of conditional means because the cue marginal is common and the labels binary. Thus the sign belongs to $V$, and distinct blocks require separation.

Conversely, $V$ is invariant under negation, and its uniform mean is zero. Set

$$\Pr(Z=v\mid X=x)=\frac{1+\theta v^\top\Sigma^+x}{|V|}.$$

The bound guarantees nonnegativity; negation symmetry gives normalization. Since $\mathbb EX=0$, the cue is uniform on $V$. Bayes' formula gives $\mathbb E[X\mid Z=v]=\theta\Sigma\Sigma^+v=\theta v$. The joint law of $(v,Y_i)$ therefore depends on $v$ only through $v_i$ in its likelihood for $Y_i$. Projection onto $v_i$ and conditional randomization given that coordinate prove Blackwell equivalence. The separation conditions give the desired partition. Finally the denominator is at least one, since $\mathbb E[(v^\top\Sigma^+X)X_i]=v_i$. $\square$

Full-rank covariance permits every partition at sufficiently small signal. If $X_2=-X_1$, merging the two hypotheses is impossible at positive signal. If $X_2=X_1$, separating them is impossible. A finite collection of feasible partitions can be matched at a common positive signal and uniform cue alphabet by taking the smallest sufficient signal bound and splitting each cue into equally many sublabels to reach a common alphabet size.

**Proposition 3 (fixed-signal feasibility).** At a specified $\theta>0$, introduce nonnegative variables $t_{xv}$ for $x$ in the support and $v\in V$. Impose

$$\sum_v t_{xv}=\Pr(X=x),\qquad
\sum_x x_i t_{xv}=\theta v_i\sum_x t_{xv}.$$

Maximize $\delta\in[0,1]$ subject to $\sum_{v:v_i\ne v_j}\sum_x t_{xv}\ge\delta$ for every cross-block pair. Feasibility with positive optimum is equivalent to the requested partition; for one block simply require feasibility. Necessity follows by coarsening an original cue to its posterior sign vector. Sufficiency follows by interpreting $t$ as a joint law: fair labels imply fair posterior signs, the conditional means give the required BSC garblings, and the positive masses give separation.

**Proposition 4 (one block, exact ceiling).** For dependent fair signs the largest common signal, allowing zero, is

$$\theta_{\max}=\inf_{\sum_i a_i=1,\ b\in\mathbb R}\mathbb E|a^\top X+b|.$$

To see this, coarsen the cue to a fair sign with conditional mean $h(X)\in[-1,1]$. Feasibility is exactly $\mathbb Eh=0$ and $\mathbb E[Xh]=\theta\mathbf1$. The attainable moments form a compact convex centrally symmetric set with support function $\mathbb E|b+a^\top X|$. Convex separation yields the condition $\theta\sum_i a_i\le\mathbb E|b+a^\top X|$ for all $(a,b)$; constraints with nonpositive sum are automatic, and the rest normalize to sum one. Compactness gives attainment. For a balanced pair of correlation $r$, the law is centrally symmetric and $b=0$ minimizes the support function. The expectation is $(1+r)/2+(1-r)|a_1-a_2|/2$, so $\theta_{\max}=(1+r)/2$. This uses classical convex separation, not a new duality theorem.

# 4. Finite-sample identification

In the construction of Theorem 1, same-block hypotheses have equal-prior classification error $1/2$ for all sample sizes. For different blocks the two cues disagree with probability $1/2$. Conditional on $j$ disagreements in $L$ independent labelled trials, the number agreeing with the first hypothesis is binomial with parameter $A$ under the first hypothesis and $1-A$ under the second. The optimal error is therefore

$$\begin{aligned}
E_L={1\over2}\sum_{j=0}^L {\binom Lj\over 2^L}\sum_{\ell=0}^j\binom j\ell
\min\{A^\ell(1-A)^{j-\ell},\; (1-A)^\ell A^{j-\ell}\}.
\end{aligned}$$

The formula follows by summing the smaller of the two likelihoods with equal priors; zero probabilities are handled directly. Bounding the minimum by the geometric mean gives

$$E_L\le\frac12\left(\frac{1+\sqrt{1-\theta^2}}2\right)^L.$$

Thus the unknown-rule error can change from chance forever to consistent identification while each known-rule prediction experiment remains equivalent. This does not imply equality of human cue processing, memory or learning effort.

# 5. Separate identification of compositional structure and transfer

Consider a prime field $\mathbb F_p$, a uniform latent vector $\vartheta\in\mathbb F_p^d$, and $L$ distinct forms with row vectors $v_i$. Compare model C (labels $v_i\vartheta$) with model H (independent uniform labels for each distinct form). Put $M=(v_i)_{i=1}^L$ and $r=\mathrm{rank}(M)$. Both models receive the same additive observation noise $N$, independent of the labels.

**Proposition 5.** The Bayes factor at the observed vector $y$ is

$$\mathrm{BF}_{C/H}(y)=p^{L-r}\Pr\{N\in y-\mathrm{im}(M)\}.$$

In the noiseless case this is $p^{L-r}$ for consistent labels and zero otherwise. Under H the observation is uniform. Under C the clean label vector is uniform over the image of $M$ because every fiber has size $p^{d-r}$; convolution with the noise gives the displayed likelihood ratio. In particular full row rank makes the two models observationally identical in training, even though their predictions for unseen forms can differ. This is a finite-field version of a classical linear estimability/likelihood argument; it is not a claim that additive grammar is inferred without a model class.

For the binary example with $a=e_1,b=e_2,c=e_3,d=e_1+e_2+e_3$, every pair is independent but all four sum to zero. Observing all four clean, consistent labels multiplies prior odds by 2. With independent bit accuracy $q$, even syndrome gives BF $1+(2q-1)^4$, odd syndrome BF $1-(2q-1)^4$. In contrast, any two forms give BF 1. The companion transmission paper uses this design to separate unseen-form generalization from model-class evidence. An independent memorizer and a structured learner may agree on every training observation; transfer is the discriminating measurement. The row-space criterion is classical linear estimability, and the syndrome formula is standard coding-theoretic reasoning. Rydel [5] is a related spectral learning preprint; the exact proposition-level comparison remains to be verified. The narrower candidate contribution is the combination with matched exposure and explicit control conditions.

# 6. Proposed tests and limits

A human study would require independently trained cue meanings, randomized channels, a direct check of equivalence margins for known-label prediction, and a separate acquisition phase with withheld candidate rules. Unrewarded generalization to fully visible scenes should be tested alongside competing exemplar and rule models. For Proposition 5, use distinct held-out forms, match per-form frequency, vary row-span membership and redundancy separately, and check for alternate serial or memorization strategies. Do not equate ideal-observer accuracy with actual participant performance. There are no new participant data, preregistration, or ethics approval in this release. Arbitrary finite data cannot identify unrestricted internal models. The 2026 learnability study [6] reports effects of quantifier structure, but it does not test the matched-channel manipulation.

# 7. Positioning and reproducibility

The sharp majority bound, Bayes-plausible posterior design, convex separation, and maximum-likelihood/Bayes classifier are known techniques. The candidate contributions are Theorems 1--2 as a joint matched-experiment construction and their explicit identification controls. Fixed-signal LP feasibility provides a testable design specification. No claim is made that the covariance-range criterion has world priority; related experiment-design literature needs an independent proof-level audit. Earlier mixture estimation, pairwise geometry and Bernstein-profile investigations are preserved in the historical archive, not asserted as additional discoveries in this focused paper. The companion reproduction package contains prior exact checks and RC93 independent small-case checks; consult its log for what actually ran.

**Disclosure.** This manuscript was developed with extensive AI assistance. The named author must review and take responsibility for every assertion before submission. No external coauthor, endorsement or peer review is claimed. The main theorems use mathematical or synthetic computations; the RC95 appendix reports separate exploratory corpus analyses.

# 8. Universal cut-profile realization

Let X be n independent fair signs and theta>0. A channel with the same known-label Blackwell experiment BSC(theta) for each coordinate has conditional posterior means E[X_i|Z]=theta V_i, V_i in {-1,1}. Conversely this posterior-mean condition implies the corresponding binary experiment is Blackwell-equivalent to the BSC. For joint labelled laws P_i=Law(Z,X_i), TV(P_i,P_j)=theta Pr(V_i != V_j). Thus the normalized pairwise TV vector lies in the cut polytope CUT(n), the convex hull of all binary cut semimetrics.

**Theorem (sharp universal threshold).** Every point of CUT(n) is simultaneously realizable if and only if 0<theta<=c_n=binom(n-1,floor((n-1)/2))/2^(n-1). This is a universal guarantee over distance profiles, not the maximal threshold for every individual profile.

Necessity: the zero distance profile requires all V_i equal almost surely. By conditional Jensen, n theta <= E|sum_i X_i| = n c_n. (The majority identity is the same classical bound used in Paper 01.)

Sufficiency: express the desired cut vector as a convex combination of antipodal sign patterns v,-v with weights w_v. Independently of X draw v according to w. Take the fair-tie majority M of v_i X_i. Then E[X_i|v,M]=c_n M v_i by exchangeability and sign symmetry. Flip M independently with probability (1-theta/c_n)/2, obtaining T. Since M is fair and T is its BSC output, E[X_i|v,T]=theta T v_i. The output Z=(v,T) is allowed, and its sign pattern V=T v realizes the chosen cut semimetric, regardless of T. Averaging over w gives exactly the desired cut vector. Each individual posterior mean has magnitude theta and mean zero, so the matched known-label BSC experiment is preserved. QED.

The construction permits arbitrary finite mixtures of cut profiles (including all partitions as a special case, but the earlier partition-specific sharper threshold c_maxblock is unchanged). Standard cut-polytope geometry and majority bounds are not new; the candidate contribution is the exact universal realizability threshold with fixed individual Blackwell information. Novelty requires comparison to posterior splitting and multi-hypothesis experiment design.

Pairwise finite-sample error: write d=Pr(V_i != V_j). On informative trials the binary label is a BSC observation with correlation theta; on other trials the two likelihoods coincide. For N independent trials K~Bin(N,d), the conditional equal-prior error is the binomial majority error with K observations, including half weight for ties. The Chernoff coefficient is 1-d+d sqrt(1-theta^2) and the equal-prior asymptotic pairwise exponent is its negative logarithm. This follows by conditional likelihood symmetry. It also recovers the classical finite-multiway minimum pairwise Chernoff exponent under the usual distinctness and finite-alphabet conditions; pairwise profiles do NOT determine exact finite multiway error.

The original majority threshold and these claims are separate from human learning, where the effective channel and prior must be measured independently.

# 9. Sharp equidistant multiway identification

## A. Sharp one-sample multiway identification at fixed equidistant pair profiles (Paper 01)

Use independent fair binary source labels, common known-label BSC correlation theta in (0,c_n], and posterior sign vector v as in RC111. For a finite cue z with mass w(z), labelled laws are P_i(z,y)=w(z)(1+theta*y*v_i(z))/2. Equal hypothesis priors 1/n. Maximizing over i separately at each (z,y) gives one-sample Bayes success exactly (1+theta*r)/n, where r=Pr(v is nonconstant): if all signs agree the sum over y of the two maxima is w(z), otherwise it is w(z)(1+theta).

Assume all normalized pair distances Pr(v_i != v_j) equal d. Set D=n(n-1)d/2 and M=floor(n^2/4). If k signs are positive, the number of disagreeing pairs is k(n-k), equal to zero on constant signs and lying between n-1 and M otherwise. Hence D/M<=r<=min(1,D/(n-1)). Both bounds are sharp for 0<=D<=M. To attain the lower bound mix constant patterns and uniformly random cuts with floor(n/2) positive signs, symmetrized under global sign reversal. For the upper bound when D<=n-1 mix constants and uniformly random singleton cuts; when D>=n-1 mix uniformly random singleton and balanced cuts with weights giving D (if n=2 or 3 the endpoints coincide and this second range is a singleton). All these exchangeable symmetric sign laws are realizable by the RC111 majority construction for theta<=c_n. Thus the exact success interval is [(1+theta*D/M)/n,(1+theta*min(1,D/(n-1)))/n]. Convex mixing realizes intermediate values. The upper endpoint for n=4,d=1/2 is (1+theta)/4, the lower (1+3theta/4)/4. Uniform even and odd parity laws attain the endpoints; theta<=c_4=3/8 is necessary for the universal realization construction, not theta=1/2. For theta=1/4 they give 19/64 and 5/16. This extends RC99's counterexample to sharp bounds in all n within the universal feasible signal range. Pairwise complete binary testing experiments match since the common conditional cue sign agreement probability and theta determine the sufficient likelihood ratio law. It does not imply matching exact multiway success at every horizon. Standard cut-size identity and majority bounds are not new.

# 10. Exact quantifier intervention and secondary human-data boundary

The [actual quantifier design](rc112/QUANTIFIER_EXPERIMENT.md) compares 'at most two' with 'between two and three', uniform counts 1–4, two visible cue bits and a common restrictor. Individual known-label accuracy is 3/4 in both channels and the full binary experiments are equivalent up to cue permutation. One channel makes the labelled laws equal; the other gives labelled TV 1/4 and one-trial Bayes success 5/8. The finite likelihood rows and exact matching are mechanized in Formal/RC115Quantifier.lean (successful run 49749245517). For 24 iid trials the two-candidate ideal observer's accuracy is approximately .96512 vs .5. Human prior, comprehension and generalization are not asserted to obey this model. See [pilot readiness](rc118/EXPERIMENTAL_ENGINEERING.md).

Secondary analysis of Ramotowska et al. (2026, DOI 10.1016/j.cognition.2026.106523) uses 372 complete participants, 395 in sensitivity, the original public OSF data, and documented missing-condition recoding. Participant-disjoint final-test accuracy prediction improves log loss with count-specific history (all-condition base .625452 vs .551069). In the 185-participant quantitative subset, a simple per-count beta prediction model achieves .526150 log loss, better than both structured count-rule prior .560102 and flat prior .563810. The structured-vs-flat difference is not stable across sensitivity samples. No evidence that this comparison establishes superiority of our observation-channel theory; no channel intervention in these data. See [corrected results](rc112/quantifier_corrected_results.json), [model competition](rc112/competition_results.json), [byte-pinned replay](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49752206684). Earlier NLI/corpus diagnostics and higher-order examples remain in [archival Paper 01](PAPER_01.md), not pooled with human acquisition evidence.

# 11. Related work and novelty boundary

Posterior splitting, cut metrics, the majority inequality and Chernoff exponents are established. The exact universal profile and sharp one-sample interval with matching known-label experiments are specific candidate contributions, not certified first results. Cross-situational word learning and referential framing are established alternatives; see Wang & Mintz (2018), DOI 10.1016/j.cognition.2017.09.006 and the [updated priority audit](rc118/PRIORITY_UPDATE.md). Exact human mechanism test and independent referee scrutiny remain open.

# References

1. Blackwell, D. (1953). Equivalent comparisons of experiments. *Annals of Mathematical Statistics*. [DOI](https://doi.org/10.1214/aoms/1177729032)
2. Ambainis, A., Kravchenko, D., Sazim, S., Bae, J., & Rai, A. (2015). Quantum Advantages in (n,d)→1 Random Access Codes. [arXiv](https://arxiv.org/abs/1510.03045) (preprint; classical majority precedent).
3. Kamenica, E., & Gentzkow, M. (2011). Bayesian persuasion. *American Economic Review*. [DOI](https://doi.org/10.1257/aer.101.6.2590)
4. Griffiths, T. L., & Kalish, M. L. (2007). Language evolution by iterated learning with Bayesian agents. *Cognitive Science*, 31, 441–480. [DOI](https://doi.org/10.1080/15326900701326576)
5. Rydel, H. (2026). A Spectral Theory of Compositional Learning. Preprint. [arXiv](https://arxiv.org/abs/2609.33708)
6. Ramotowska, S., van Maanen, L., & Szymanik, J. (2026). Adult learning of a novel quantifier tracks semantic universals. *Cognition*, 273, 106523. [DOI](https://doi.org/10.1016/j.cognition.2026.106523)

7. Arieli et al. (2021). Feasible Joint Posterior Beliefs. https://doi.org/10.1086/714993
8. Papoutsidakis et al. (2023). Efficient Evaluation of the Probability of Error of Random Coding Ensembles. https://arxiv.org/abs/2305.09450

## Formal verification status — RC167

RC147 majority construction and its combinatorial count law passed individual Lean axiom audits. All seven RC156 declarations (including zero-profile necessity and labelled-TV) passed the individual axiom audit in run 49776743096. The finite common-observation channel necessity and attainment are now supported by audited modules; the full Blackwell equivalence and multiway attainment bridges are analytical. The general attaining cut laws and Bayes multiway formula are analytical. The corrected public-data replay passed at RC160; human intervention and independent review remain open.

See the [current review gate](rc166/CURRENT_REVIEW_GATE.md) and [bounded priority screen](rc164/VERIFICATION_AND_PRIORITY.md). Candidate declarations are not verified until exact compilation and axiom checks pass.

Fixed baseline RC161: [all 397 main and 8 bridge declarations audited](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49775167951). All six exact-commit workflows passed. Extended mathematical claims must be assessed separately.

**Frozen-library verification update (RC174):** the exact RC172 build passed all 449 main declarations and 8 RC101 bridges, including every RC166 actual-unit theorem. See [final certificate](rc174/FINAL_LEAN_CERTIFICATE.md). This certifies the encoded library, not the remaining analytical extensions, priority or empirical linguistic conclusions.

**RC175 review scope:** see [claim-to-proof mapping and analytical bridges](rc175/CLAIM_SCOPE.md), [short review targets](rc175/REVIEW_BRIEFS.md), and [bounded literature comparison](rc176/PRIORITY_COMPARISON.md). The exact frozen Lean certificate remains unchanged. This draft is for independent critique, not an announcement of priority or a complete theory of language evolution.

## RC179 — external criticism and narrowed interpretation
See [response and proofs](rc179/RESPONSE_AND_PROOFS.md), [four-scene example in Polish](rc179/REVIEW_NOTE_PL.md), and [experimental designs](rc179/EXPERIMENTS.md). New exact computations and analytical arguments are separate from the frozen Lean certificate; neither novelty nor human explanation has been established. The quantifier acquisition and decision architecture claims must not be conflated.

## RC185 release scope
[Current release gate and closest literature](rc185/RELEASE_GATE.md). RC179–185 provides conditional analytical extensions, not new Lean certificates or independent empirical verification. No general historical emergence or priority claim.

## Current review scope (RC198)
The frozen [476+8 certificate](rc193/FINAL_CERTIFICATE.md) supersedes earlier counts. RC190–191 add finite full-class identifiability and exact noncomparability in the matched known-rule experiment, with the fourteen RC191 declarations certified. [RC192](rc192/DESIGN_ROBUSTNESS.md) and [RC194](rc194/QUOTA_EXPERIMENT.md) are separate analytical/computational extensions; their predictions are ideal-observer benchmarks. [Local instrument](rc198/DEMONSTRATOR.md) and RC196 analysis are synthetic QA only. No human confirmation, priority determination or independent review.
