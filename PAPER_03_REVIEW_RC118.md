---
title: "Reusable Boolean inventories: fee transitions, discontinuous information frontiers and storage separation"
author: "Konrad Spyrka"
date: "16 December 2026"
status: "RC118 consolidated review candidate; extensive AI assistance; not independently reviewed"
---

# Abstract

A fixed inventory of reusable Boolean queries is chosen before observing a public decision task. We prove an all-optima architecture phase for paid additional queries, characterize the attainable labelled-TV versus gross regret set, and give an exact parametric discontinuity with a classification of optimal inventories near the jump. Universal preservation of action-only labelled TV requires one stored cut per task, whereas perfect decisions may need only logarithmic storage. We extend to equal-prevalence stochastic labels, give a deterministic-label counterexample, and solve a four-scene robust minimax instance. The fee and regret-budget models are distinct. The ordering of task scores, not a linguistic universal, drives the score-cut result. The linguistic interpretation requires separately tested assumptions. RC179 supplies a counterfactual observation-channel model without threshold payoff, not an unconditional emergence theorem.

**Scope.** Mathematical claims are conditional on their explicit model. No new human participants have been recruited; secondary analyses and proposed experiments are identified separately. See [review gate](rc118/REVIEW_GATE.md) for precise verification and remaining obligations.


# 1. Motivation and model

Natural-language inventories do not lexicalize every logically possible meaning. Existing explanations include learning biases, minimal description length, dynamic update rules, and lexicon--composition trade-offs [1–5]. We isolate a different variable: the cost of accessing additional reusable predicates when an agent must make decisions in a physical task. The formal result is about an optimized inventory of tests. Interpreting those tests as words requires independent linguistic evidence.

There are $n\ge4$ hidden scenes with scores $0\le e_0<\cdots<e_{n-1}\le1$ and positive probabilities $p_i$ summing to one. The public task price $t$ has law $\nu$ on $[0,1]$, independent of the hidden scene. Activating yields expected payoff $e_i-t$, and abstaining yields zero. Before observing the price, the designer chooses an inventory of at most $m$ distinct nonconstant Boolean predicates on scenes. Complements are identified as the same predicate (orientation is free). After observing the price, a decoder may use any deterministic adaptive tree, with a free first lookup and fee $\gamma\ge0$ for every subsequent lookup. No other scene information, noise, or predicate-specific storage cost is present. Randomization cannot improve the maximum expected payoff. Repeated reads of a noiseless bit are redundant. Thus finitely many trees suffice per price, and a measurable optimal policy exists, choosing a fixed tie-breaking order.

Define the loss relative to full free scene information, inclusive of lookup fees. Let $R_m$ denote the minimum loss with at most one lookup, and $F_m(\gamma)$ the unrestricted optimum. A monotone inventory contains only score cuts $\mathbf1[i\ge j]$ up to complement. Let $x_+=\max(x,0)$ and

$$D_i=\int \min\{p_i(t-e_i)_+,\,p_{i+1}(e_{i+1}-t)_+\}\,d\nu(t).$$

We assume $D_{\min}=\min_i D_i>0$, equivalently that the price law gives positive mass to every open adjacent score gap. We fix $2\le m\le n-2$. These assumptions are essential to the strict theorem.

# 2. The architecture theorem

**Theorem 1.** There is a positive critical fee $\Gamma_m\le B:=(e_{n-1}-e_0)/4$ such that:

- At $0\le\gamma<\Gamma_m$, every optimal inventory contains a nonmonotone predicate, and every optimal policy makes additional lookups with positive probability.
- At $\gamma>\Gamma_m$, every optimal inventory consists of exactly $m$ distinct score cuts, and no optimal policy makes additional lookups with positive probability.
- At $\gamma=\Gamma_m$, a score-cut optimum and a nonmonotone optimum making additional lookups both exist (RC96 extends this to arbitrary price laws; see supplement).

For a policy $P$ (including its inventory and its price-contingent trees), let $L(P)$ denote its decision regret excluding fees and $H(P)$ its expected number of paid lookups. The exact critical fee is

$$\Gamma_m=\sup_{P:H(P)>0}\frac{R_m-L(P)}{H(P)}.$$

The supremum is attained for all price laws by RC96 C1–C2 (see supplement; the original finite-support argument below remains valid).

*Proof, Step 1: monotone inventories.* A full signature of score cuts identifies an interval of scores. Conditional means of successive intervals strictly increase. For a fixed price, the Bayes action on the full signature is either constant or a cut between those intervals; that cut is already in the inventory. No paid lookup can improve on the best one-read policy.

*Step 2: one-read reduction.* Fix any one-read policy. For each nonconstant predicate used on a set of prices of positive measure, the optimal orientation is fixed: the action-1 group must have a higher conditional mean than the action-0 group, or the orientation never beats both constants. We may choose constants at ties. Let $J$ be the set of prices where a particular predicate $h$ is used in this orientation. Independence of scene and price implies its contribution to expected payoff on $J$ is

$$\nu(J)\sum_i p_i h(i)(e_i-\bar t_J),$$

where $\bar t_J$ is the mean price conditional on $J$. Replacing $h$ by the cut at $\bar t_J$ weakly improves this expression. If the oriented predicate has an inversion ($i<j$, $h(i)=1$, $h(j)=0$), the improvement is strict: the two scores are distinct, so at least one is assigned an action with strictly suboptimal payoff at the mean price. Replace all used predicates simultaneously, retaining their price sets and removing duplicates and constants. This uses at most the original budget and proves that a cut inventory attains $R_m$.

*Step 3: strictness.* If a nonmonotone predicate is used with positive probability by a one-read optimum, Step 2 strictly improves it. Otherwise only cuts are used (up to null price sets). If fewer than $m$ cuts are present, there is a missing adjacent boundary. Add its cut, dropping an unused nonmonotone predicate if needed. The two adjacent scenes were indistinguishable by all previous cuts. At prices in their gap, regret before adding the cut was at least the integrand of $D_i$, even if the decoder were given the full previous signature. Afterwards it can activate exactly the scenes above the new boundary, achieving zero regret there. It can retain the previous policy elsewhere. Improvement is at least $D_i>0$. Hence only $m$-cut inventories attain $R_m$ in the one-read regime.

*Step 4: a strictly better free-composition code.* Take a best $m$-cut inventory. It partitions the scores into $m+1<n$ cells. Refine one nonsingleton cell at an internal adjacent gap. The conditional means of the new subcells lie on opposite sides of every interior price in that adjacent gap. Refinement strictly improves the Bayes payoff on a positive-price-mass set. Encode the new $m+2$ cells by distinct signatures of $m$ bits, possible since $2^m\ge m+2$ for $m\ge2$. At zero fee read all bits for free. If encoding introduces a constant or duplicate bit, remove it; the code remains feasible. Consequently $F_m(0)<R_m$.

*Step 5: upper bound on the fee.* For any conditional distribution of a score $E$ in $[a,b]=[e_0,e_{n-1}]$, the maximum gain of perfect information over the best constant at price $t$ is

$$\mathbb E(E-t)_+-(\mathbb E E-t)_+\le\frac{(t-a)(b-t)}{b-a}\le B$$

for $t\in[a,b]$, and zero otherwise. To prove the first bound, majorize the convex positive-part function by the secant on $[a,b]$ and maximize the resulting Jensen gap over the mean. This applies also after conditioning on a first free lookup. A paid continuation costs at least $\gamma$ on its branch; if $\gamma\ge B$ it cannot strictly improve the Bayes payoff. Thus $F_m(\gamma)=R_m$ there.

*Step 6: exact frontier.* A fixed policy has loss $L(P)+\gamma H(P)$. Since $F_m(\gamma)\le R_m$, equality holds precisely when every policy with $H(P)>0$ has loss at least $R_m$, equivalently $\gamma\ge\Gamma_m$. Steps 4--5 give $0<\Gamma_m\le B$. Strictly above the boundary every positive-$H$ policy costs strictly more than $R_m$, and Step 3 forces every optimum to have exactly $m$ cuts. Strictly below, the optimum beats $R_m$, so Step 1 excludes all-cut inventories and paid lookups must occur. At the boundary the one-read cut optimum ties the global optimum. With finitely many prices there are finitely many deterministic policies, and a positive-$H$ policy attaining the maximum ratio also ties there. It cannot be monotone by Step 1 and strict improvement at smaller fee. $\square$

# 3. Quantitative separation and robustness

Let $a_0=(\min_i p_i)\min_i(e_{i+1}-e_i)$ and $\delta=a_0D_{\min}/(a_0+B)>0$.

**Theorem 2.** Every inventory containing a nonmonotone predicate has one-read regret at least $R_m+\delta$.

*Proof.* Take its best one-read policy, and let $v$ be the price mass where it uses nonmonotone predicates. The inversion argument in Step 2 improves payoff by at least $a_0v$: for the inverted pair, the regret at the mean price is at least $\min(p_i,p_j)(e_j-e_i)\ge a_0$. Alternatively remove all nonmonotone predicates and switch to the best constant on those price sets, losing at most $Bv$. There is now space for a missing cut whose addition improves payoff by at least $D_{\min}$ by Step 3. Both comparisons produce feasible inventories. The original gap is at least $\max(a_0v,D_{\min}-Bv)\ge\delta$. $\square$

Write $G=\Gamma_m$ and $d_0=R_m-F_m(0)>0$.

**Theorem 3 (all price laws).** In the low-fee regime the gap of every monotone inventory above optimum is at least $(1-\gamma/G)d_0$. In the high-fee regime $G<\gamma<B$, the gap of every nonmonotone inventory is at least

$$\delta\frac{\gamma-G}{B-G}.$$

For $\gamma\ge B$ strictly above $G$, the gap is at least $\delta$. If $G=B$, only this last high-fee case is needed.

*Proof.* The global loss is the infimum of affine policy costs, hence concave. Interpolate between $F_m(0)$ and $F_m(G)=R_m$ and use Step 1 for the low-fee bound. For a nonmonotone inventory, truncate an arbitrary policy after the free read, replacing any paid continuation by the best conditional constant. Decision regret increases by at most $B$ times the probability of a paid continuation, bounded by $BH$. Theorem 2 implies $L+BH\ge R_m+\delta$. By the definition of $G$, $L+GH\ge R_m$ (also for $H=0$). Hence

$$L+\gamma H-R_m\ge\max\{\delta-(B-\gamma)H,(\gamma-G)H\}.$$

For $G<\gamma<B$, minimize the right side over $H\ge0$ by intersecting the two lines; for $\gamma\ge B$ use the first term. $\square$

**Perturbation corollary.** Keep the same inventory and nonrepeated-query policy class. Let the joint law of scene and price differ in TV by at most $\kappa$ from the reference law, and permit correlated bit flips sampled once per trial with each predicate's conditional flip probability at most $\epsilon$. A fixed policy's cost lies in $[0,U]$, $U=1+\gamma(m-1)$. Coupling the noisy and noiseless outputs gives a change bounded by $U\min(1,m\epsilon)$; TV changes expectations by at most $U\kappa$. Minimizing over policies preserves the uniform bound $\eta=U[\kappa+\min(1,m\epsilon)]$. If the reference architecture gap exceeds $2\eta$, every perturbed optimum belongs to the reference-optimal architecture class. This sufficient condition does not assert a unique transition under arbitrary noise, price dependence, repeated sampling, or heterogeneous costs. Uniformly bounded changes of storage cost can be added to $\eta$.

# 4. Exact computation and diagnostic design

A one-read optimum partitions the ordered scores into $m+1$ intervals. For a block $I$ define mass $W_I=\sum_{i\in I}p_i$, mean $\bar e_I$, and cost

$$C_I=\int\left[\sum_{i\in I}p_i(e_i-t)_+-W_I(\bar e_I-t)_+\right]d\nu(t).$$

Its Bayes action is available using one cut or a constant. Therefore $R_m$ is the minimum of $\sum_I C_I$ over $m+1$ consecutive nonempty blocks. Dynamic programming over final block endpoints computes it exactly. For a uniform price law, $\int_0^1(e-t)_+dt=e^2/2$, so $C_I=\frac12\sum_{i\in I}p_i(e_i-\bar e_I)^2$. This is standard weighted scalar quantization (cf. [6]). For uniformly distributed continuous scores on $[0,1]$ in the one-read problem, a block of length $\ell$ costs $\ell^3/24$; Jensen gives optimum equal lengths and $R_m=1/[24(m+1)^2]$. This continuous-score calculation is separate from the finite all-optima theorem.

For fixed inventories and finite price support, adaptive policy cost can be computed recursively. At a compatible set of scenes, compare stopping at the best constant with every unused predicate; the latter incurs the lookup fee (zero at the root) times branch probability plus the costs of its two resulting branches. Retaining nondominated pairs of free-decision regret and expected paid reads produces the exact finite frontier. Enumerating all predicates modulo complement and all inventories gives an exact, exponentially expensive algorithm, not a practical large-scale solver.

## 4.1 Four scenes, two predicates: exact formula

For $n=4,m=2$, define $r_{ij}(t)=\min\{p_i(t-e_i)_+,p_j(e_j-t)_+\}$ for $i<j$, and $D=\min_j\int r_{j,j+1}d\nu$. The three pair matchings $M_k$ are $(01,23),(02,13),(03,12)$. Define

$$R_k(t,\gamma)=\sum_{(i,j)\in M_k}\min\{r_{ij}(t),\gamma(p_i+p_j)\},$$

$$C(\gamma)=\min_{k<l}\int\min(R_k(t,\gamma),R_l(t,\gamma))d\nu(t).$$

The global optimum is $\min(D,C(\gamma))$. Proof: an injective two-bit dictionary uses all four signatures, hence its two tests correspond to two distinct matchings. After the first free lookup each branch contains two scenes; either stop or pay to distinguish them. The root can be chosen after observing price. This gives $C$. A noninjective inventory has at most three signatures. Fix its optimized decoder; for each signature the integrated utility of a scene of score $e$ is affine in $e$, by independent prices. Reassign each scene to the best of these at most three affine functions, using a fixed tie order. The maximizing cells are intervals, and utility cannot decrease. Giving all cell identities for free can only improve it further. One adjacent pair must remain merged, giving regret at least $D$. A two-cut inventory merging the minimizing pair attains $D$. Under positive $D_i$, Theorem 1 proves the crossing and the strict class separation; concavity and eventual strict inequality of $C$ above $D$ give a unique crossing. No general closed-form root is claimed.

For equal scene masses, scores $(0,1/3,2/3,1)$ and prices $(1/6,1/2,5/6)$ equiprobably, direct substitution yields $D=1/72$, $C(\gamma)=\min(\gamma/3,1/36)$, and $\Gamma_2=1/24$.

![Exact optimal architecture for the four-scene midpoint design.](figures/phase.png){width=95%}

For arbitrary positive $p_i$ and adjacent gaps $d_i=e_{i+1}-e_i$, the largest achievable $\min_iD_i$ over independent price laws is

$$\left[\sum_i\frac{p_i+p_{i+1}}{p_ip_{i+1}d_i}\right]^{-1}.$$

Indeed the maximum of the tent $r_{i,i+1}$ is $p_ip_{i+1}d_i/(p_i+p_{i+1})$, achieved where its two arguments match. Each tent is supported on its own gap; to achieve a common minimum $D$, the gap must get probability at least $D$ divided by its maximum. Summing gives the upper bound; assigning precisely these masses to the tent peaks attains it. With $n$ equal scene masses and scores spanning at most one, Cauchy--Schwarz maximizes this at equally spaced scores, giving $1/[2n(n-1)^2]$. This optimizes a mathematical utility contrast for a near-full cut inventory, not statistical power for human subjects.

# 5. From ecological scores to linguistic interpretations

The theorem orders a scalar physical score, not natural-language argument inclusion. A sufficient bridge is a physical success state $Y\in\{0,1\}$ with prior odds $O_0$, and observations inside a designated group $A$ that are conditionally iid Bernoulli with parameters $0<p_0<p_1<1$ given $Y$. Let $B$ be the observed property, $n_A=|A|$, $k=|A\cap B|$. If outside observations carry no additional information, the posterior odds are

$$O=O_0\left(\frac{p_1}{p_0}\right)^k\left(\frac{1-p_1}{1-p_0}\right)^{n_A-k}.$$

The score $e=\Pr(Y=1\mid\text{observations})$ depends on counts alone and increases strictly in $k$ at fixed $n_A$. On the stipulated score quotient a score cut therefore gives a candidate extensional decision predicate $Q_U(A,B)=q(|A|,|A\cap B|)$ that is conservative, permutation-invariant, and monotone in its second argument (up to complement), under these premises. Such a monotone rule is positively convex. Taking logs gives a common affine boundary $k>\alpha n_A+\zeta$ for a fixed posterior threshold strictly between zero and one; weak inequality or ties are resolved by the specified cutoff. This provides a cross-domain family, but does not imply every quantifier has this form. Conditional exchangeability, locality and the physical task interface are substantive assumptions, not facts proved about human ecology.

The all-optima theorem applies to a finite set of distinct score values. If multiple scenes share a score, the result can be applied on the score quotient **when candidates are defined on that quotient**. It must not be silently strengthened to say that every optimal predicate on a richer scene space is constant within score ties. Root decisions can be context-dependent; a reusable compositional meaning also requires contextual equivalence (see the companion synthesis). Free orientation cannot predict lexical polarity or the cost of negation. An action test need not be a literal determiner. These are explicit limits of the linguistic interpretation.

# 6. Related work and falsifiability

Denić and Szymanik [1] analyze numeral inventories and morphosyntactic complexity, including data from 128 languages. Carcassi [2] proposes compositional abstraction in an evolutionary semantic framework. Incurvati and Sbardolini [3] derive lexical restrictions from update rules. Van de Pol et al. [4] investigate description lengths of quantifiers; Ramotowska et al. [5] report experimental acquisition advantages for several universal properties, with no additional convexity effect in their design. Our paper does not refute these accounts. Rather, it supplies a candidate distinct result: optimization over all Boolean inventories and adaptive decoders under a fixed capacity, with an explicit fee threshold and strict architecture separation on both sides. Bayes-risk quantization [6] and costly decision trees [7] are important mathematical precedents. Neither generic concavity nor the use of score thresholds is claimed new. Whether the all-optima statement follows from an existing theorem remains a reviewer question.

A diagnostic experiment would fix scenes, candidate predicates and inventory capacity, vary an externally calibrated additional lookup fee, and measure both selected inventories and actual lookup policies. The four-scene midpoint design is a feasible starting point. Separate transfer probes must vary grammatical scope, physical scope and action cost independently, include new domain sizes and unrewarded truth judgments, and compare task-specific, lexical and hybrid models. A study of the optimal adaptive code alone would not demonstrate the origin of quantifier universals. The present paper contains no new participant data or evidence of empirical superiority. The RC95 corpus analyses do not test this mechanism. A mathematical counterexample under the exact hypotheses refutes the theorem; a human null effect refutes only a calibrated empirical interpretation, not the formal implication.

**Disclosure and reproducibility.** Extensively AI-assisted mathematical manuscript. No external coauthor, endorsement, ethics approval or independent review is claimed. The named author must review and take responsibility for the manuscript. Exact small-case enumeration, source notes, and synthetic experiment code are included in the release; test counts are not independent proofs. The general-budget theorem is analytical, not extrapolated from enumeration. Open extensions include unrestricted grammar, correlated price/scene laws, varying storage costs, and general noisy-phase behavior. They are not needed for the narrowly stated theorem.

# 7. Fixed-dictionary attainable region and hidden randomization

## 1. Fixed-inventory attainable region

Use RC108's finite scene law p, public price t, ordered scores s, deterministic meanings b,d, and h=b−d. Let I be a *single* reusable inventory of at most m arbitrary Boolean predicates, canonicalized up to complement; every query result and choice is visible to the observer. For every fixed price, a policy is a finite adaptive binary tree of queries from I. Redundant queries (previously observed or constant on the current cell) have no additional scene information and can be removed; a query cannot be reused along a nonredundant path, so depth ≤m. The full transcript determines a terminal cell C. For deterministic policies the conditional gross regret with Bayes-optimal action at each leaf and labelled TV are

    R_t(T) = Σ_C min(Σ_{x∈C} p_x(s_x−t)_+, Σ_{x∈C} p_x(t−s_x)_+),
    V(T)   = Σ_C |Σ_{x∈C} p_x h_x|.

The expected paid reads H(T) are Σ over paid internal nodes C of p(C), with the first query free. For an objective constraining total decision cost rather than gross regret substitute R_t(T)+γH(T). Choosing the Bayes action is without loss for this objective: given the transcript it minimizes regret, and the final action is a function of the transcript and any public coin. This is NOT a cost-optimality assumption in RC108's unrestricted action-channel frontier.

Permit public independent randomization over trees (the chosen tree identity is supplied). TV of the tagged mixture is exactly the mixture of the TVs, not merely an upper bound. This distinction matters: hidden seeds can merge transcripts and potentially lower TV further. For fixed I, finite price law ν, the set of attainable cost/TV pairs is the weighted Minkowski sum, over prices, of the convex hulls of the finitely many tree points. For budget B, use the lower boundary of this set intersected with cost≤B. It is piecewise linear and convex as a function of B on its feasible domain. Proof: at each price choose tree mixture; both coordinates are affine in the weights, and conversely every convex combination is realizable by a public coin. The direct cross-product enumeration is equivalent to taking separate hulls and merging their ordered edge slopes. The union over fixed inventories is a finite union of compact convex sets, **not necessarily convex**. Randomizing over inventories with public tags would convexify the union but is not the fixed-inventory model.

For arbitrary bounded Borel price law, the same result holds in integral form. Let U_I be the finite tree set and measurable k_T(t)≥0 be the expected cost of T at price t. The achievable set is

    S_I = { ∫ Σ_T z_T(t)(k_T(t),V(T)) dν(t) : z_T≥0, Σ_T z_T=1 a.e. }.

It is convex and compact: the admissible z are a weak-* closed subset of the unit ball of a finite product of L∞(ν) (closedness of positivity follows by testing every nonnegative integrable function), hence weak-* compact by Banach–Alaoglu; the two coordinates are continuous because the integrands are bounded, hence in L¹. All points attain their costs. For feasible B the exact value is

    inf_{(R,V)∈S_I,R≤B} V = sup_{λ≥0}[∫ min_T (V(T)+λ k_T(t)) dν(t) − λ B].

Weak duality is pointwise. Strong duality: the value function extended by +∞ below its minimum feasible cost is proper, convex, nonincreasing and lower semicontinuous by compactness, thus its closed convex epigraph is the intersection of its supporting halfspaces. Finite slope supports are nonpositive (constant for budgets above a zero-leakage optimum, or above the minimum V); the resulting representation by affine minorants is exactly the displayed supremum. At the left endpoint the supremum need not be attained at finite λ. At each finite λ the minimum over measurable policies is realized by a deterministic measurable selector (finite tree family; smallest index breaking ties). For piecewise affine cost functions its breakpoints are finite, so the integral is explicit for piecewise polynomial densities. Compactness also implies existence of a globally optimal fixed inventory. This closes the *existence and exact variational characterization* of the finite-scene constrained frontier for arbitrary bounded price laws, but not a closed-form formula for all inventories or the original all-optima architecture phase theorem.

For a fixed inventory and λ the inner minimization has the exact recursive dynamic program, with state (C,J,first) consisting of current cell, remaining bits, and first-query flag. The stop value is |Σ_C p_x h_x|+λR_t(C). A valid split b gives λγ p(C) if paid, plus the two child optima with b removed. Take the minimum of stop and all valid splits. Proof by induction on |J|. With gross-only budget γ=0. This permits computing the tradeoff without enumerating all tree combinations; choosing I globally still has exponential worst-case size. No efficiency claim beyond this recursion.

## 1. Model and normalization

Scene x has mass p_x>0, real score s_x, public independent price t. Correct action a_t(x)=1 iff s_x>t (assume no ties). An inventory contains at most m Boolean predicates, identifying complements. A randomized policy chooses queries, stops, and acts from the observed answers and independent random coins, with no side information about x. The observer sees the ordered query identities, answers, and termination. Gross regret is the expectation of |s_x-t| times the indicator of an incorrect action. For two label laws b,d in [0,1], h=b-d, the joint law of transcript and a Bernoulli label gives V_t= sum_tau |sum_x p_x h_x P(tau|x)|. This is the ordinary TV of the two joint experiments (the contributions from labels 0 and 1 cancel the factor 1/2). V is its average over public t. Bayes action given a transcript minimizes regret without changing the trace. The budget is an upper bound on regret; there is no query fee in the explicit example. Redundant queries reveal no new scene information; deleting them preserves the trace partition for a deterministic tree. For arbitrary randomized policies use an independent seed to select a deterministic tree and delete redundant queries after fixing the seed. The next lemma ensures no hidden seed lowers the original TV.

## 2. Hidden randomization lemma

For a fixed complete trace tau, C_tau is precisely the set satisfying its listed query-answer constraints. Conditional on an independent seed u, the trace has likelihood either 0 everywhere or 1_C_tau(x): whether the seed chooses each query and stops at this particular history depends only on u and the recorded history. Write the indicator of this event in seed space as g_tau(u). The hidden-seed likelihood is c_tau 1_C_tau(x), c_tau=integral g_tau du. Thus its absolute contrast is c_tau |sum_C p_x h_x|. Revealing the seed gives integral g_tau |sum_C p_x h_x| du, exactly the same value. Sum over traces (Tonelli for a countable trace space). With any finite inventory and almost-surely finite policies, this permits reduction to finite mixtures of normalized deterministic trees (only finitely many reduced trees). Regret is also averaged over the seeds. Randomized terminal actions cannot lower regret compared to the optimal leaf action; if observed, their randomization follows the same factorization. The claim is not valid for arbitrary garblings, hidden query identities or scene-dependent side information. Tagging an inventory chosen anew per decision still changes the fixed-inventory constraint.

## 3. Exact discontinuity on a parameter family (new)

Four ordered scores s=(0,1/3,2/3,1), p=(1-4q,q,q,2q), 0<q<=1/5. Deterministic labels b=1_{3}, d_label=1_{1,2}, both prevalence 2q. Write h weighted masses=(0,-q,-q,2q). Prices t=(1/6,1/2,2/3+d), 0<d<=1/6, with positive weights w1,w2,w3 summing to 1. Suppose w3*d<=min(w1,w2)/6. At most two predicates. Define B*=q*w3*d and L=2/d. Then for 0<=B<B*,

    F(B)=2q(w1+w2+2w3)-L B,

and F(B*)=2q(w2+w3). In particular the jump equals 2q*w1. The action-only unrestricted channel attains 2q(w2+2w3)-L B for 0<=B<=B*. We do not claim a closed formula above B* except for the original RC109 instance.

Proof. The minimal scene mass is q. A noninjective inventory identifies two distinct scenes. Some represented cut separates them. If this cut is t1 or t2, the regret averaged over prices is at least q*w_j/6>=B*. Otherwise the pair is scenes 2,3 and the minimum margin at t3 is d, giving q*w3*d=B*. For any action channel the regret R_t bounds the probability of departing from the correct action by R_t/d because every margin at every price is at least d. Changing action changes the L1 contrast by at most twice the mass of flips (|h_x|<=1); data processing from trace to action therefore implies V_t+L R_t >= correct-action TV, which is 0,2q,4q for the three prices. In an injective two-bit dictionary all four codes occur, so every root splits 2+2. At t1 a zero-regret tree must isolate scene 0, hence isolate also its root companion (nonzero contrast of magnitude at least q). The remaining cells have opposite total contrast, implying TV>=2q. A deterministic tree with positive regret at t1 has regret >=q/6, so V_t+L R_t>=2q there as well. Averaging proves the injective lower bound 2q(w1+w2+2w3) and the general lower bound 2q(w2+2w3) on V+LR. The hidden-coin lemma and linearity extend these to randomized policies.

Attainment: identify subsets by scene indices. Inventory {6,12} (mask bit x identifies scene x) realizes the per-price partitions 0/1/23 ; 01/23 ; 0/1/2/3, with zero regret and V=2q(w1+w2+2w3). Keeping the first two trees and using 01/23 at t3 incurs regret B*: the action on 23 is positive since 2q(1/3-d)>=qd. It lowers TV by 2qw3. Mix these policies inside the same inventory to obtain the exact lower segment. At B*, inventory {2,14} realizes 0/123 ; 0/1/23 ; 0/1/23, with R=B*, V=2q(w2+w3). This reaches the universal lower bound. For the unrestricted action-only bound, randomize flipping only scene 2 at t3, from negative to positive, with probability B/B*. Its TV drops by 2qw3*(B/B*), as the action contrast there remains of one sign. Thus the original example is an interior family of positive jumps relative to the equal-prevalence parameter manifold whenever the displayed inequalities are strict. QED.

## 4. General finite-inventory jump criterion

For any finite collection of nonempty compact convex attainable regions S_I in R^2, let r_I=min R and F_I(B)=min{V:(R,V) in S_I,R<=B}. Each F_I is continuous on [r_I,infty): compactness yields lower semicontinuity; right continuity at r_I follows by the same compactness and monotonicity; continuity at interior follows from finite convexity. For B0 strictly above global feasibility minimum, the left limit of F=min_I F_I equals min over r_I<B0 of F_I(B0), since only finitely many entry budgets occur. The value/right limit is min of this and the entrant minimum min_{r_I=B0}F_I(B0) (empty minimum is infinity). Hence a jump occurs iff the entrant minimum is strictly smaller; jump magnitude is their difference. At every other budget the finite lower envelope is continuous. The attainable regions here are convex within each inventory because of independent tree mixtures; bounded continuous price laws give compactness via RC109's weak-* argument. Finite price laws give polygons. This is an elementary finite-envelope theorem, not a general novelty claim for nonconvex optimization.

## 5. General storage theorem; balanced-label correction

Let A be any finite family of deterministic binary tasks a:X→{0,1} on positive-mass scenes. Let N be the number of equivalence classes of scenes under their complete task signatures. Let K be the number of distinct nonconstant task bipartitions modulo complement. With arbitrary Boolean predicates, perfect decisions for every task require and suffice ceil(log2 N) predicates: distinct signatures require distinct inventory codes, and encoding the classes realizes sufficiency.

To preserve action-only TV for EVERY deterministic label pair, every perfect trace must be constant within each action class. Indeed if u,v share the action but have distinct traces, singleton meanings yield TV difference p_u+p_v-|p_u-p_v|=2min(p_u,p_v)>0. For a mixture, the nonnegative differences average and the finite set of singleton pairs detects every bad deterministic component. The first nonredundant query must therefore be the exact task cut, modulo complement. Conversely querying that cut suffices. So exactly K predicates are necessary and sufficient. Threshold tasks at every gap give N=n,K=n-1.

Stronger: the same K threshold holds if labels may be stochastic but all have the SAME prevalence 1/2. For same-action u,v, set c=min(p_u,p_v)>0, h(u)=c/p_u,h(v)=-c/p_v, h=0 elsewhere; b=(1+h)/2,d=(1-h)/2 are valid probabilities with equal prevalence 1/2. Their action-only contrast is zero, while separated traces contribute 2c. This proves the same root argument with balanced labels. This also extends the RC109 summed singleton-gap bound to balanced stochastic labels.

Negative result: equal-prevalence DETERMINISTIC labels do not imply K in general. With p=(1,1,3,7)/12, the only nontrivial balanced contrasts are the swaps of scenes 0 and 1 (unique subset sums of 3,7 and number of unit-mass scenes). For three threshold tasks, inventory {12,10} encodes four distinct scenes. At t1 query 12, then 10 only on 01; at t2 query 12; at t3 query 12, then 10 only on 23. When scenes 0 and 1 share an action, they share the transcript; when their actions differ, their transcripts differ. Thus every balanced deterministic contrast preserves TV exactly using two predicates, not three. More generally, if all subset masses are distinct no nontrivial balanced deterministic pairs even exist. For uniform p the singleton proof does apply to equal-prevalence deterministic labels. Exact criterion for arbitrary balanced deterministic family and a fixed perfect transcript partition: for each contrast and action class, all weighted leaf contrasts must have the same weak sign (triangle equality). One may not replace this by a simple pairwise opposite-sign graph because cancellation within leaves matters.

# 8. Exact all-optima classification and worst-case balanced information

## 1. All optimal inventories near the discontinuity

Use the four-scene family of the main RC110 note, with the strict conditions 0<d<1/6 and w3*d<min(w1,w2)/6. Canonical mask representations are 2,4,6,8,10,12,14 (complements identified). For EVERY budget 0<=B<B*, the complete set of optimal inventories is {{6,12},{10,12}}. At B=B*, the complete set is {{2,14},{12,14}}.

Proof: Below B*, no noninjective inventory is feasible. A two-bit injective inventory must use two of {6,10,12}. Equality with the affine lower bound requires equality in each per-price bound, since all price weights are positive. At the second price any positive regret gives a strict inequality V_t+(2/d)R_t>2q: the action-only bound with constant 12 is already valid, and 2/d>12. Thus each supported deterministic tree must decide t2 perfectly and have V_t=2q. If 12 is absent, either root (6 or 10) separates scenes 2 and 3. Since a perfect t2 decision also separates scene 3 from 0,1, it isolates scene 3 in its own transcript cell. The contrast is 2q, forcing total TV>=4q, contradiction. Thus 12 is required. Both {6,12} and {10,12} realize the same endpoints used in the main proof: query 12 then the other predicate in branch 01 at t1; query 12 alone at t2; query 12 then the other predicate in branch 23 at t3, or stop after 12 for the cost endpoint. Mix the t3 endpoints. This proves necessity and sufficiency at every budget in the lower segment.

At B*, an injective inventory cannot attain the lower value, since its bound gives 2q(w1+w2+w3), larger by 2qw1. The strict assumption implies that any collision spanning t1 or t2 costs strictly more than B*. Therefore the sole possible nonsingleton signature class is {2,3}, and the other two classes are {0},{1}. At t3, every policy incurs regret >=qd, so feasibility at B* forces zero regret at t1,t2 and minimal regret qd at t3. Since d<1/6, the unique Bayes-optimal action on {2,3} is positive. Both t2 and t3 have TV>=2q (their action TV), and equality globally forces V_t1=0. In a perfect t1 tree, scene 0 is separated from 1,2,3. Zero TV is possible only if 1,2,3 share one cell: class 1 has contrast -q and class {2,3} has +q. The root must therefore be cut 14. The other bit, while preserving the collision 2,3 and distinguishing 0 and 1, is either 2 or 12. Both inventories attain B* and the stated V; {2,14} uses the main witness, {12,14} queries 14 at t1 and 12 at t2,t3. Mixtures cannot evade the conditions since all per-tree excesses are nonnegative. QED.

Boundary cases (d=1/6 or equality of the price-mass condition) can admit additional ties and are not covered by this all-optima statement. The value theorem still holds on the closed-inequality parameter range.

Independent exact verification: node rc110/verify_architectures.js enumerates every canonical inventory, exact per-price partition scores, minima and affine lower bounds at each strict parameter configuration. Results are saved in architecture_results.json. It checks the complete sets of candidate optimal inventories at zero, along the affine lower segment (by affine support and explicit endpoints from the main note), and at entry.

## 2. Exact worst-case balanced semantic excess for a deterministic perfect trace

Fix any deterministic task a and perfect deterministic transcript f, so f refines a. In each action class A, let M_A=p(A) and let m_C be the masses of its transcript cells. For stochastic meanings b,d with prevalence 1/2, the exact supremum over all pairs of the extra TV is

    sup [V(f)-V(a)] = sum_A 2 max_{J subset of cells in A} min(sum_{C in J} m_C, M_A-sum_{C in J} m_C).

Proof: write z_C=sum_C p_x(b_x-d_x), so |z_C|<=m_C. Within an action class, the excess is sum_C |z_C|-|sum_C z_C|=2 min(P,N), where P is the sum of positive z_C and N is the absolute sum of negative z_C. Taking J to be the positive cells bounds this by 2 min(sum_J m_C,M_A-sum_J m_C). For attainment choose a maximizing J independently per class. Assign nonnegative cell contrasts in J with total c=min(mass(J),mass(A\J)), respecting each cell mass, and nonpositive contrasts outside J with total -c, respecting their capacities. Such assignments exist by the defining minimum. Put h(x)=z_C/m_C on each cell, b=(1+h)/2,d=(1-h)/2. Every class has zero aggregate contrast, hence each meaning has prevalence 1/2, the action TV is zero, and equality holds simultaneously in all classes. QED.

This is an exact deterministic-transcript quantitative statement, not a minimax formula for randomized policies: a single contrast must serve all sampled trees. In particular with uniform scenes a nontrivial split forces excess at least 2/n. It gives a stronger diagnostic than counting cells alone and exposes the subset-sum dependence for unequal masses.

# 9. Robust minimax

In the finite perfect-decision model, write z_x=p_x(b_x-d_x) for balanced stochastic labels of prevalence 1/2. Precisely the contrasts in P={z: |z_x|<=p_x, sum_x z_x=0} are realizable, via b=(1+z/p)/2, d=(1-z/p)/2. Vertices of P have at most one nonsaturated coordinate: two interior coordinates permit an opposite perturbation preserving the sum. Conversely feasible points with all but one saturated are vertices.

For fixed task distribution, inventory I, and perfect observable trees T, define excess for contrast z as E_T(z)=sum_cells |sum_C z|-sum_action_cells |sum_A z|. With fixed I and public mixtures of perfect trees, the objective max_z E(z) need NOT be convex in z because of the subtraction. However on each cone of fixed signs of action-cell sums for all tasks, subtraction is linear, and the objective is convex. Intersect P with these finitely many closed sign halfspaces. A maximum is attained on one of the resulting polytope vertices, which need not be original vertices of P. Thus an exact finite LP for mixture weights is obtained by constraining excess at every vertex of every nonempty sign cell. Minimize over feasible inventories externally. This closes the minimax optimization as a finite exact characterization; it does not claim polynomial complexity or a closed formula for arbitrary n. It explicitly avoids the false shortcut of maximizing a difference of convex functions only at original contrast-polytope vertices.

## Exact four-scene example — full stochastic minimax theorem

Uniform scene probabilities, three equally frequent nontrivial threshold decisions, two binary predicates, zero regret. Write h=b-d with |h_i|<=1 and sum h_i=0. The total weighted contrast z_i=h_i/4. There are exactly three injective canonical dictionaries: {6,10}, {6,12}, {10,12}. Their sharp minimax excess TVs are respectively 1/2, 1/6 and 1/3, even with arbitrary public randomization within the chosen dictionary. The overall optimum is 1/6, and only {6,12} is optimal among complement-normalized dictionaries.

For an extreme threshold a perfect two-bit tree necessarily separates the endpoint from its root companion. The minimum refinement has the endpoint and companion singleton plus a remaining pair. For a balanced deterministic contrast h in {-1,1}^4 with two signs of each type, its extra TV is 1/2 iff endpoint and companion have the same sign, otherwise zero. Further refinement cannot reduce TV.

Lower bounds. For {6,12}, the possible endpoint-companion pairs across both extreme thresholds lie in two of the three antipodal two-plus/two-minus classes; each extreme contributes at least 1/2 summed across those two classes. Averaging the two contrasts and three thresholds yields >=1/6. For {6,10} the two possible classes are the two cross classes of the middle cut, where the middle threshold forces four singleton leaves and excess 1 for each cross class. Each extreme contributes at least 1/2 summed over the same classes. Averaging yields >=1/2. For {10,12}, the companion of either extreme endpoint must be one of scenes 1 or 2. The single balanced stochastic contrast h=(0,1,-1,0) forces extra TV >=1/2 at both extremes, hence >=1/3. All these lower bounds hold for randomized mixtures by linearity in tree weights.

Upper bounds. For {6,12} choose at t1 the singleton pair (0,3) and at t3 the singleton pair (2,3), with remaining pairs (1,2) and (0,1) respectively; use only the correct middle cut at t2. The sum of the two extreme excesses, multiplied by four, is
E=|h2|+|h0+h3|+|h2+h3|-|h0|.
We prove E<=2. If h2,h3 have opposite signs, the triangle inequality gives E<=|h2|+|h3|+|h2+h3|=2 max(|h2|,|h3|)<=2. Otherwise by global sign reversal assume h2=c>=0,h3=d>=0. If h0>=0, then E=2(c+d)<=2 since h1=-(h0+c+d)>=-1. If h0=-u<=0, then E=2c+2max(d-u,0). When d<=u this is <=2c<=2; otherwise it is 2(c+d-u)=-2h1<=2. Hence the sum of extreme excesses <=1/2, and the task average <=1/6. For {6,10}, choose t1 singleton pair (0,2), t3 singleton pair (0,3) and all singletons at t2. The same inequality after reversing the extreme endpoints and relabeling interior scenes bounds the sum of extreme excesses by 1/2. The middle excess is at most 1; hence the average <=1/2. For {10,12}, choose any minimally refined perfect trees at both extremes and only the cut at t2. Each extreme splits its nonendpoint action class into a singleton companion and its remaining pair; the triangle deficit is at most twice the singleton mass 1/4, i.e. 1/2. Hence the average <=1/3. These constructions and lower bounds prove the theorem.

For only balanced deterministic contrasts the value of {10,12} is instead 1/6: choose different companion sign classes at the two extremes, use the middle cut, and each deterministic contrast incurs at most one extreme excess. This distinction between deterministic and stochastic meanings is substantive; restricting a robust maximization to original box vertices would give the wrong answer.

Independent verification: verify_robust.js enumerates every sign-cell vertex by exact determinant arithmetic, checks legal perfect partitions, and evaluates explicit rational primal and dual certificates. There are 17 vertices, including nonvertices of the original balanced-contrast box. All three primal and dual values agree exactly. Results in robust_results.json. This is a finite exact certificate, not a Lean formalization of the general sign-cell reduction.

# 10. Quantitative capacity gap

## C. Positive quantitative storage gap (Paper 03)

Fix n positive-mass scenes and K distinct nonconstant binary task cuts with positive weights w_t, sum 1. Restrict to one inventory of at most m arbitrary binary predicates, perfect decisions, complete observable query paths, independent private random seeds, and balanced stochastic meanings of prevalence 1/2. Assume some such inventory can make all tasks perfect. Let p_min=min_x p_x. Let J be tasks whose cut is absent from the chosen inventory. For each unordered scene pair u,v define balanced contrast z_u=c,z_v=-c, c=min(p_u,p_v), all other entries zero. For any deterministic perfect tree, if u,v have the same action and distinct transcript cells the excess labelled TV is 2c; otherwise it is zero (if actions differ their cells necessarily differ and both TVs equal 2c). Hidden-seed equivalence from RC110 permits averaging over all deterministic trees.

Every tree on an omitted nonconstant cut has a first nonredundant query. Since its partition is not the task cut, it splits at least one pair in the same action class; otherwise the query would be constant on each of the two classes and would be the cut or constant. Thus summing the excess over the binom(n,2) pair contrasts, for each omitted task, yields at least 2p_min. Integrate over tasks and tree randomization. The maximum over all balanced contrasts is at least the average over the pair contrasts, hence at least 2p_min*sum_{t in J}w_t/binom(n,2). With m<K the omitted weight is at least the sum of the K-m smallest task weights. This bound holds uniformly over all feasible randomized policies and inventories. It can be loose; RC111 exact four-scene minimax remains stronger for its instance. It is an explicit robustness margin for the zero-excess capacity theorem, not a universal cognitive limit.

# 11. Formal and empirical scope

The original normalized four-scene exact frontier has a verified Lean IsLeast theorem (RC110.exact_frontier). RC118 targets the deterministic balanced-label storage lower bound and symbolic parametric lower inequalities; see [formal closure](rc118/FORMAL_CLOSURE.md) and [parametric formalization](rc118/PARAMETRIC_FORMALIZATION.md). Do not treat pending compilation, analytic proofs or exhaustive finite checks as full general mechanization. The earlier continuous-price coexistence and broader all-optima proofs are in [archival Paper 03](PAPER_03.md) and its cited supplements. The exact finite fee pilot has optimum cut inventories at gamma=1/12 and nonmonotone inventories at gamma=1/48; coexistence at 1/24 is a tie, not a suitable primary contrast. The gross-regret-budget TV jump uses a different model and different control variable. The transfer task must separate actual truth judgments from physical choices and incentives, as specified in [experimental engineering](rc118/EXPERIMENTAL_ENGINEERING.md). No participant results. Restricted release, multi-task privacy, active feature acquisition and TV tradeoff optimization are prior art; see [priority update](rc118/PRIORITY_UPDATE.md). Only the specific reusable-inventory theorems are candidate contributions.

# References

1. Denić, M., & Szymanik, J. (2024). Recursive numeral systems optimize the trade-off between lexicon size and average morphosyntactic complexity. *Cognitive Science*. [DOI](https://doi.org/10.1111/cogs.13424)
2. Carcassi, F. (2026). Compositionality and the lexicon in evolutionary semantics. Preprint. [arXiv](https://arxiv.org/abs/2606.27228)
3. Incurvati, L., & Sbardolini, G. (2023). Update rules and semantic universals. *Linguistics and Philosophy*, 46, 259–289. [DOI](https://doi.org/10.1007/s10988-022-09362-1)
4. van de Pol, I., Lodder, P., van Maanen, L., Steinert-Threlkeld, S., & Szymanik, J. (2023). Quantifiers satisfying semantic universals have shorter minimal description length. *Cognition*. [Article](https://www.sciencedirect.com/science/article/pii/S001002772200138X)
5. Ramotowska, S., van Maanen, L., & Szymanik, J. (2026). Adult learning of a novel quantifier tracks semantic universals. *Cognition*, 273, 106523. [DOI](https://doi.org/10.1016/j.cognition.2026.106523)
6. Varshney, K. R., & Varshney, L. R. (2008). Quantization of prior probabilities for hypothesis testing. *IEEE Transactions on Signal Processing*. [arXiv](https://arxiv.org/abs/0805.4338)
7. Saettler, A., Laber, E., & Cicalese, F. (2015). Approximating decision trees with value dependent testing costs. *Information Processing Letters*, 115, 594–599. [DOI](https://doi.org/10.1016/j.ipl.2015.02.006)

8. Ji & Carin (2007). Cost-sensitive feature acquisition and classification. https://www.sciencedirect.com/science/article/pii/S0031320306004808
9. A Survey on Active Feature Acquisition Strategies (2026). https://ijcai.org/proceedings/2026/860


# RC119 update — complete parametric frontier

The former restriction to B below or equal to the entry budget has been removed. See [the full theorem and proof](rc119/FULL_PARAMETRIC_FRONTIER.md), which gives all four segments, all attainable budgets and two new per-price affine supports, using a single fixed inventory throughout the upper segments. Independent exact-integer regression results are in [full_frontier_results.json](rc119/full_frontier_results.json). The normalized real-parameter theorem and raw-inventory equivalence now have successful individual Lean compilation and axiom audits (RC151 run 49769492213); the general-policy and physical-scaling bridges retain the separate analytical scope described in [RC152 compiler evidence](rc152/COMPILER_CLOSURE.md).

## Formal verification status — RC167

RC122 exact_full_frontier, RC145 exact_raw_frontier, RC150 two_mask_normalization and all five RC159 arbitrary-tree frontier statements have positive individual Lean axiom audits. The [general measurable independent-seed reduction](rc159/CLOSURE_AND_GENERAL_POLICY.md) is analytical, not yet kernel-verified. RC163 hidden-regret and positive-scale IsLeast bridges passed individual axiom audits; All fourteen RC166 actual-unit identities and the end-to-end actual feasible-set theorem passed the complete RC172 build and axiom audit. All four RC168 measure-theoretic averaging declarations passed the individual axiom audit in run 49777441175; the full history-to-representative derivation remains analytical. RC172 resolves the nine compiler-reported goals in RC166; the full aggregate build and axiom audit succeeded. The general all-optima architecture theorem remains analytical. Neither mathematical certification nor a human lexical interpretation is fully complete.

See the [current review gate](rc166/CURRENT_REVIEW_GATE.md) and [bounded priority screen](rc164/VERIFICATION_AND_PRIORITY.md). Candidate declarations are not verified until exact compilation and axiom checks pass.

Fixed baseline RC161: [all 397 main and 8 bridge declarations audited](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49775167951). All six exact-commit workflows passed. Extended mathematical claims must be assessed separately.

## Architectural commitment sensitivity (RC169)

Allowing an independent trial-specific choice of the inventory, instead of a fixed shared inventory, makes the frontier continuous. See [proof and exhaustive integer fixture replay](rc169/RANDOM_INVENTORY_BOUNDARY.md). This is a separate relaxation, not the original storage constraint.

[RC173 exhaustive boundary audit](rc173/BOUNDARY_AUDIT.md) verifies the whole budget axis for 772 rational parameter fixtures, separately from formal proof.

**Frozen-library verification update (RC174):** the exact RC172 build passed all 449 main declarations and 8 RC101 bridges, including every RC166 actual-unit theorem. See [final certificate](rc174/FINAL_LEAN_CERTIFICATE.md). This certifies the encoded library, not the remaining analytical extensions, priority or empirical linguistic conclusions.

**RC175 review scope:** see [claim-to-proof mapping and analytical bridges](rc175/CLAIM_SCOPE.md), [short review targets](rc175/REVIEW_BRIEFS.md), and [bounded literature comparison](rc176/PRIORITY_COMPARISON.md). The exact frozen Lean certificate remains unchanged. This draft is for independent critique, not an announcement of priority or a complete theory of language evolution.

## RC179 — external criticism and narrowed interpretation
See [response and proofs](rc179/RESPONSE_AND_PROOFS.md), [four-scene example in Polish](rc179/REVIEW_NOTE_PL.md), and [experimental designs](rc179/EXPERIMENTS.md). New exact computations and analytical arguments are separate from the frozen Lean certificate; neither novelty nor human explanation has been established. The quantifier acquisition and decision architecture claims must not be conflated.

## RC181 — separate information-selection hypothesis
[Conditional all-optima theorem for noisy counts](rc181/THEOREMS.md), with arbitrary Boolean candidates, gives a distinct information-gain criterion that prevents constant-rule collapse. It also provides an exact no-go result and finite identity-leak phase diagrams. This is not a consequence of the fee theorem, not a comprehensive quantifier theory, and not covered by the frozen Lean certificate. [Falsification protocol](rc181/FALSIFICATION_PROTOCOL.md).

## RC185 release scope
[Current release gate and closest literature](rc185/RELEASE_GATE.md). RC179–185 provides conditional analytical extensions, not new Lean certificates or independent empirical verification. No general historical emergence or priority claim.

## Current review scope (RC198)
The [476+8 frozen certificate](rc193/FINAL_CERTIFICATE.md) includes finite RC186 bridges but does not certify every general analytical selection result. The decision fee and gross-regret-budget frontiers remain distinct. [RC185](rc185/BINOMIAL_CHANNEL.md) and [RC186](rc186/PHASES.md) give conditional count-noise phases and counterexamples; no general monotonicity explanation follows. Paper 01 acquisition tests do not establish free lexical choice or population selection. Independent proof-level review, priority, and separate empirical tests remain open.
