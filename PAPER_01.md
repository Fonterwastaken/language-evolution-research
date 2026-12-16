---
title: "Matched predictive experiments and the identification of meanings"
author: "Konrad Spyrka"
date: "16 December 2026 | RC104 | Draft for critical review"
---

# Abstract

The predictive value of an observation for a known binary meaning need not determine how well that observation identifies an unknown meaning. We study observation channels that preserve the full Blackwell experiment for predicting each candidate truth value while changing which candidates are distinguishable. For independent fair binary labels we prove a sharp feasibility condition for any prescribed partition of indistinguishable candidates. For dependent fair labels we characterize the feasible partitions at positive small signal using the range of their covariance matrix, and give an exact finite linear feasibility program at fixed signal. We derive the exact pairwise identification error and distinguish evidence for a compositional model from evidence for unseen expressions. The mathematical constructions provide controls for learning experiments; they neither establish matched human difficulty nor prove a linguistic universal.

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

# RC94 supplement: semantic entailment constrains matched experiments

For binary truth rules $h,g$ on a common scene law with common cue channel $Z$, one-trial TV between the labelled observations equals $\mathbb E|\mathbb E[h-g\mid Z]|$. If $h\le g$ almost surely, this is $\Pr(h\ne g)$ regardless of cue channel. In particular distinct nested rules cannot have the same fair truth marginal. The balanced matched-experiment construction must not be applied directly to strict entailment. With positive-only examples, for nested events $E\subset F$ of positive mass, full-scene TV is $1-\Pr(E)/\Pr(F)$ and can be reduced by masking. Proofs and Polish examples: [RC94 semantic diagnostics](SEMANTIC_DIAGNOSTICS_PL.md). These are separate observation regimes, not participant results.

# RC95: held-out contextual diagnostics (separate empirical task)

In the original preprocessed LingFeatured NLI corpus (2,432 rows; [source](https://github.com/grant-TraDA/factivity-classification/blob/main/data/17_10_2021/df.csv); Ziembicki et al., [paper](https://doi.org/10.1017/S1351324923000220)), the annotated factivity-only rule yields 2,080 correct predictions (85.53%) and 352 exceptions. We withhold normalized verbs and exact premises simultaneously using connected-component folds. A smoothed contextual count model yields 88.28% accuracy and .3634 log-loss versus .4783 for factivity alone; it recognizes none of 107 contradictions. An independent evidence comparator yields 87.95% accuracy, .3826 loss and only 1/107 contradictions. These are exploratory cross-validated classifier results, not a demonstration of the matched-channel theorem. Expert factivity annotations are not an independent human prior. The corpus contains neither world-scene truth channels nor controlled acquisition. Artificial feature masks with equal marginals vary in performance and ordering depends on score. See [empirical report](EMPIRICAL_REPORT.md) for all comparisons, leakage controls and source pins. No empirical conclusion about semantic acquisition follows directly.

# RC96 — multiway identification and transmission link

Exact finite-sample Bayes success for B equally likely blocks and L labelled observations is the binomial-count random-code formula in [RC96 mathematics, B](MATHEMATICS_RC96.md). The block success tends to one below the classical BSC capacity threshold and zero above; individual success is divided by block size. This is a specialization of classical random coding, not a new coding theorem. The same channel and prior give an exact posterior-sampling block retention/identification link (RC96 E), not merely an analogy. In the historical NLI data, nested group-held-out class-prior decision adjustment recovers 59/107 contradictions vs 1/107 for unadjusted independent evidence, macro F1 .7158 vs .6023; accuracy falls from 87.95% to 85.69% and contradiction precision is 26.58%. These are diagnostic results, not direct acquisition evidence. See [RC96 empirical report](EMPIRICAL_RC96.md). No prospective participant data.

# RC97 — identification by pairwise disagreement

Let $d_{ij}$ be the probability that the two posterior signs disagree under the common cue marginal. For matched BSC accuracy $A>1/2$ and $L$ independent labelled trials, the equal-prior pairwise Bayes error is

$$E_L(d)=\sum_{k=0}^L\binom{L}{k}d^k(1-d)^{L-k}e_k(A),$$

where $e_k(A)$ is the ordinary $k$-trial binary testing error for Bernoulli$(A)$ versus Bernoulli$(1-A)$. Conditioning on cue disagreement proves the formula; agreement observations cancel in the likelihood ratio. The error decreases strictly with $d$ for $L\ge1$ and satisfies

$$\frac12(1-d)^L\le E_L(d)\le\frac12[1-d+d\sqrt{1-\theta^2}]^L.$$

A union bound on pairwise likelihood comparisons gives a multiway design bound for distinct blocks using their smallest disagreement distance. Pair distances do not generally determine the exact multiway error. This extends the independent-block calibration without asserting novelty for the classical Hellinger bound. Full derivation: [P1-97](MATHEMATICS_RC97.md). The corpus diagnostic remains separate from the acquisition theorem.

# RC99 — higher-order geometry and priority boundary

Even with the same independent four-sign source, common uniform cue alphabet, every known-label BSC and every pairwise disagreement distance matched, the one-trial four-way identification success differs between uniform, even-parity and odd-parity cue laws. At signal $\theta=1/4$ the respective successes are $39/128$, $19/64$ and $5/16$. The explicit common-source channel and proof are in [RC99 proof audit](RC99_PROOF_AUDIT.md). Thus pairwise learning curves cannot determine full multiway identification. This is a model-level counterexample, not human evidence. Related joint posterior feasibility (Arieli et al. 2021) and exact random coding ensemble error (Papoutsidakis et al. 2023) must be credited; see [priority audit](PRIORITY_RC99.md). Global priority and external review remain open.

# References

1. Blackwell, D. (1953). Equivalent comparisons of experiments. *Annals of Mathematical Statistics*. [DOI](https://doi.org/10.1214/aoms/1177729032)
2. Ambainis, A., Kravchenko, D., Sazim, S., Bae, J., & Rai, A. (2015). Quantum Advantages in (n,d)→1 Random Access Codes. [arXiv](https://arxiv.org/abs/1510.03045) (preprint; classical majority precedent).
3. Kamenica, E., & Gentzkow, M. (2011). Bayesian persuasion. *American Economic Review*. [DOI](https://doi.org/10.1257/aer.101.6.2590)
4. Griffiths, T. L., & Kalish, M. L. (2007). Language evolution by iterated learning with Bayesian agents. *Cognitive Science*, 31, 441–480. [DOI](https://doi.org/10.1080/15326900701326576)
5. Rydel, H. (2026). A Spectral Theory of Compositional Learning. Preprint. [arXiv](https://arxiv.org/abs/2609.33708)
6. Ramotowska, S., van Maanen, L., & Szymanik, J. (2026). Adult learning of a novel quantifier tracks semantic universals. *Cognition*, 273, 106523. [DOI](https://doi.org/10.1016/j.cognition.2026.106523)

7. Arieli et al. (2021). Feasible Joint Posterior Beliefs. https://doi.org/10.1086/714993
8. Papoutsidakis et al. (2023). Efficient Evaluation of the Probability of Error of Random Coding Ensembles. https://arxiv.org/abs/2305.09450

# RC100 empirical uncertainty and ablation

All six prior confusion matrices were reproduced on the pinned original source. On fixed group-held-out predictions, 4,000 paired connected-component bootstrap draws give a nominal 95% interval [.0653,.1384] for the nested class-prior decision adjustment's macro-F1 difference versus independent evidence (point +.1134). The largest component contains 43.5% of all observations. Excluding its predictions, the difference remains +.1047; no retraining is implied. Dropping expert factivity and independently tuning the class-prior correction reduces macro-F1 from .7158 to .4901 (delta −.2257, interval [−.2718,−.1277]). The strong dependence on annotated factivity and potentially related features reinforces that this diagnostic is not evidence of acquisition or semantic identifiability. See [RC100 empirical report](EMPIRICAL_RC100.md) for all limitations.

# RC102 — task-optimal transcripts and known-meaning controls

A labelled meaning-hypothesis channel is induced by a task-optimal transcript: $A(y,b|i)=\sum_x \mu(x)Q(y|x)\mathbf1[b_i(x)=b]$. Two optimal four-scene policies with the same inventory and cost preserve each candidate's known-label erasure experiment across arms, yet unknown-meaning MAP success changes from $7/12$ to $2/3$. The corresponding posterior-sampling return changes from $41/72$ to $47/72$. This is a different controlled experiment from the common-BSC assumptions of Theorems 1–2. A higher-fee optimum can have lower scene-identification accuracy but higher meaning-identification accuracy. See [RC102](rc102/RESEARCH_RC102.md) for constructions, exact checks and limits. It is not evidence of human acquisition or empirical priority.

### RC102 empirical sensitivity
Fresh grouped refits after deleting the largest NLI component give mean nested-minus-NB0 macro-F1 +.05907 (30/30 positive); fixed-component training bootstrap gives +.08357 (89/100 positive). Removing expert semantic annotations strongly degrades classification. This is diagnostic, not semantic acquisition. See `rc102/EMPIRICAL_RETRAIN.md`.

## RC103 review addendum — entailment and predictive equivalence

For nested truth-label probabilities b≤d, with common scene distribution and observation channel and explicit binary truth labels, the one-trial TV distance is exactly E[d−b], independent of the observation channel. Equal truth rates then imply equality on positive-mass scenes. This prevents extending matched fair-label constructions directly to strict entailment pairs. Positive-only examples are a distinct protocol. The posterior-category inverse is formalized, with exact A/B channel reconstructions. See rc103/RESEARCH_RC103.md B–C and rc103/SEMANTIC_REVIEW_PL.md. The new statements do not establish matched human difficulty.

# RC104 — exact learning-curve limits for deterministic truth labels

The one-trial nested-label invariance in RC103 does not extend to repeated trials. For any two deterministic truth functions with disagreement probability D and marginal truth rates α,β, equal-prior optimal n-trial error with any common scene channel is bounded below by (1−D)^n/2 (full scene) and above by the Bayes error for Bin(n,α) versus Bin(n,β) (labels alone). Both bounds and all intermediate values are attainable by a common reveal/erasure channel. A nested example with α=1/4,β=3/4 gives identical one-trial errors 1/4 but two-trial errors 1/8 versus 1/4. This is a distinction between learning protocols, not a new general testing inequality. Proof and independent exact checks: [RC104](rc104/RESEARCH_RC104.md) §A.

## Independent semantic diagnostic

RC104 evaluates English CommitmentBank projection ratings on 733 complete items, holding out verb identities. Given factivity and embedding strongly predict ratings, and a context rating adds modest accuracy, with a negative leave-genre-out contrast on WSJ. This is not a Polish NLI replication or acquisition experiment. See [methods and results](rc104/EMPIRICAL_COMMITMENTBANK.md).

## RC105 two-label sharp fixed-signal extension

See [RC105 §§A–B](rc105/RESEARCH_RC105.md) for a necessary and sufficient common-channel posterior coupling criterion, attainable fixed-BSC score envelope (including unequal strengths) and exact equal-strength all-horizon Bayes risk. This follows from classical posterior splitting and Fréchet inequalities; no foundational priority claim.

## RC106 robustness update
The strongest task-optimal A/B witness actually has an unknown-meaning Blackwell ordering, with exact prior/noise gaps, not just scalar differences at fair priors. General noisy full-scene acquisition has a binomial-mixture formula; nesting implies TV invariance but not equal Bayes risk under skewed hypothesis priors. See [RC106](rc106/ROBUSTNESS_RC106.md), §§1–2.

## RC107 formal verification update
See [claim-level coverage](rc107/FORMAL_CLOSURE.md) and [exact CI evidence](VERIFICATION_RC107.md). The finite A/B cell construction, explicit stochastic degradation and arbitrary-prior decision comparison are separated from the general posterior-coupling theory. The recursive all-horizon inequality and canonical finite catalogue have specific encoded statements. The complete original feasibility, coding and asymptotic arguments remain broader than the formal library. See [specific prior art](rc107/PRIORITY_RC107.md); no verified worldwide priority or human-learning result is claimed.

## RC108 — task-induced identifiability obstruction and exact tradeoff

The [new general theorem](rc108/THEOREMS_RC108.md) gives a sharp TV–gross-decision-regret frontier for unrestricted common stochastic action channels and a lower bound for any task transcript admitting a common action decoder. Zero regret and positive price mass in every adjacent score gap prohibit complete merging of distinct deterministic meanings. Under sparse price support the coarsest indistinguishability partition is characterized by weighted label sums in the bins defined by observed cuts. The original task-optimal A/B pair retains a strict Chernoff-exponent separation; the product extension uses separate inventory constraints and independent meaning indices. This is not a single shared-budget task or a human experiment. See [formal scope](rc108/FORMAL_SCOPE_RC108.md) for precise mechanization boundaries and separate CI evidence.

## RC109 — bounded dictionary obstruction

The unrestricted RC108 frontier need not be attainable with a fixed two-predicate inventory. The [weighted exact counterexample and general cut theorem](rc109/THEOREMS_RC109.md) show that the full visible transcript can contain strictly more information about a hidden meaning than the task's action; even the attainable TV/regret frontier can be discontinuous as the budget permits a different fixed dictionary. Simultaneous equality for every pair of meanings requires a root predicate for every nontrivial cut. The result requires public tree-choice randomization (or deterministic trees), independent price and positive scene masses; no statement about arbitrary hidden-randomness channels or human acquisition. The fixed-finite-hypothesis multiway error exponent follows from standard pairwise Chernoff theory; finite-sample error still depends on higher-order geometry.


## RC111–RC115 extension

RC114–115: identical-law hypothesis classes give an irreducible Bayes error 1−Σ_C max_{i∈C}π_i, with exponentially decaying excess. In the shared fair binary experiment, MAP error is (1−V)/2 and posterior-sampling retention is between V² and V. Full proof, precise assumptions, remaining formal obligations: [RC111–RC115 supplement](rc115/THEOREMS_RC111_115.md). No independent priority or new human evidence.
