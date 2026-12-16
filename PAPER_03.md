---
title: "A sharp monotonicity transition in adaptive lexical inventories"
subtitle: "An ecological decision model of the price of composition"
author: "Konrad Spyrka"
date: "16 December 2026 | RC104 | Draft for critical review"
---

# Abstract

Why might a language lexicalize monotone predicates rather than shorter but more computationally demanding codes? We analyze a finite decision problem in which arbitrary binary predicates compete for a fixed inventory and adaptive evaluation incurs a fee after the first lookup. For any intermediate budget $2\le m\le n-2$, positive scene probabilities, independent task prices, and positive value of distinguishing every adjacent pair of scores, we prove a strict all-optima architecture transition: below a positive critical fee every optimal inventory contains a nonmonotone predicate, whereas above it every optimum consists exclusively of $m$ distinct score cuts, up to complement. The critical fee is characterized exactly by a policy frontier. We derive quantitative separation and robustness for arbitrary price laws, and explicit four-scene examples. Ecological locality and order conditions link score cuts to familiar quantifier properties, but the decision model does not itself establish lexical semantics, cognitive costs, or historical language origins.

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

The score $e=\Pr(Y=1\mid\text{observations})$ depends on counts alone and increases strictly in $k$ at fixed $n_A$. A score cut therefore gives an extensional quantifier $Q_U(A,B)=q(|A|,|A\cap B|)$ that is conservative, permutation-invariant, and monotone in its second argument (up to complement), under these premises. Such a monotone rule is positively convex. Taking logs gives a common affine boundary $k>\alpha n_A+\zeta$ for a fixed posterior threshold strictly between zero and one; weak inequality or ties are resolved by the specified cutoff. This provides a cross-domain family, but does not imply every quantifier has this form. Conditional exchangeability, locality and the physical task interface are substantive assumptions, not facts proved about human ecology.

The all-optima theorem applies to a finite set of distinct score values. If multiple scenes share a score, the result can be applied on the score quotient **when candidates are defined on that quotient**. It must not be silently strengthened to say that every optimal predicate on a richer scene space is constant within score ties. Root decisions can be context-dependent; a reusable compositional meaning also requires contextual equivalence (see the companion synthesis). Free orientation cannot predict lexical polarity or the cost of negation. An action test need not be a literal determiner. These are explicit limits of the linguistic interpretation.

# 6. Related work and falsifiability

Denić and Szymanik [1] analyze numeral inventories and morphosyntactic complexity, including data from 128 languages. Carcassi [2] proposes compositional abstraction in an evolutionary semantic framework. Incurvati and Sbardolini [3] derive lexical restrictions from update rules. Van de Pol et al. [4] investigate description lengths of quantifiers; Ramotowska et al. [5] report experimental acquisition advantages for several universal properties, with no additional convexity effect in their design. Our paper does not refute these accounts. Rather, it supplies a candidate distinct result: optimization over all Boolean inventories and adaptive decoders under a fixed capacity, with an explicit fee threshold and strict architecture separation on both sides. Bayes-risk quantization [6] and costly decision trees [7] are important mathematical precedents. Neither generic concavity nor the use of score thresholds is claimed new. Whether the all-optima statement follows from an existing theorem remains a reviewer question.

A diagnostic experiment would fix scenes, candidate predicates and inventory capacity, vary an externally calibrated additional lookup fee, and measure both selected inventories and actual lookup policies. The four-scene midpoint design is a feasible starting point. Separate transfer probes must vary grammatical scope, physical scope and action cost independently, include new domain sizes and unrewarded truth judgments, and compare task-specific, lexical and hybrid models. A study of the optimal adaptive code alone would not demonstrate the origin of quantifier universals. The present paper contains no new participant data or evidence of empirical superiority. The RC95 corpus analyses do not test this mechanism. A mathematical counterexample under the exact hypotheses refutes the theorem; a human null effect refutes only a calibrated empirical interpretation, not the formal implication.

**Disclosure and reproducibility.** Extensively AI-assisted mathematical manuscript. No external coauthor, endorsement, ethics approval or independent review is claimed. The named author must review and take responsibility for the manuscript. Exact small-case enumeration, source notes, and synthetic experiment code are included in the release; test counts are not independent proofs. The general-budget theorem is analytical, not extrapolated from enumeration. Open extensions include unrestricted grammar, correlated price/scene laws, varying storage costs, and general noisy-phase behavior. They are not needed for the narrowly stated theorem.

# RC94 supplement: independently test lexical content

Compare literal readings of Polish *co najmniej dwóch* (at least two) and *dokładnie dwóch* (exactly two): the third positive member distinguishes the two, and changing objects outside the grammatical restrictor does not change either truth value. The latter is a legitimate nonmonotone meaning. Distinguish truth from action by independently changing grammatical restrictor, physical target, and payoff, with unrewarded truth judgments after learning. Include contradiction and entailment probes and separate pragmatic infelicity from contradiction. The proposed physical ecology predicts optimal tests under stated assumptions; it does not identify lexical meaning without this additional evidence. The factivity examples and existing Polish NLI corpus by Ziembicki, Seweryn and Wróblewska (https://doi.org/10.1017/S1351324923000220) motivate a complementary diagnostic, not a result of Paper 03. See [RC94 semantic diagnostics](SEMANTIC_DIAGNOSTICS_PL.md).

# RC95: empirical boundary

The RC95 corpus reanalysis finds that contextual and morphological cue combinations can affect held-out prediction under artificial matched masks. It does not measure lookup costs or literal truth after learning. Neither the UniMorph nor LingFeatured NLI dataset contains the intervention required by the architecture theorem. Hence the price-of-composition hypothesis remains empirically untested. Inference from a factivity label alone is imperfect, but this neither establishes nor refutes the score-cut mechanism. See [empirical report](EMPIRICAL_REPORT.md) for the actual analyses and competing models. The separate physical cost manipulation and transfer diagnostics remain essential.

# RC96 — arbitrary-price coexistence and strict bound

The original theorem restricted boundary coexistence to finite price support. [RC96 mathematics C](MATHEMATICS_RC96.md) strengthens it to every independent price law under the original finite-scene hypotheses, by finite inventory compactness and Lipschitz continuity. At γ=Γ_m a nonmonotone optimum with positive expected paid reads exists together with a cut optimum; every such nonmonotone boundary optimum has H≥δ/(B−Γ_m), and 0<Γ_m≤B−δ/(m−1)<B. Thus the original caveat about atomless price support is superseded. The uniform-price equal-four-scene case has exact Γ=(1−1/√2)/12 with expected paid reads 1/(3√2) on the injective optimum and zero on the cut optimum. The independently enumerated finite tree policies and exact continuous integration corroborate the example. No direct corpus or human test of the cost hypothesis exists; [experiment draft](EXPERIMENTS_RC96.md).

# RC97 — sharp four-scene price-design bound

For equally likely ordered scenes and two predicates, put $h_i=(e_{i+1}-e_i)/8$, the peak adjacent regret. Among independent price laws with positive integral in every gap,

$$\max_\nu\Gamma_2(\nu)=\frac{2h_0h_2}{h_0+h_2}.$$

This is attained by placing masses proportional to $1/h_i$ at gap midpoints; the same number is a supremum among atomless laws. The proof uses the pointwise optimal adjacent matching and the bound on clipped regret; see [RC97 mathematics](MATHEMATICS_RC97.md). At equally spaced scores of span one, the maximal threshold is $1/24$. For arbitrary strictly ordered scores of span at most one the supremum is $1/16$, approached as the interior gap shrinks and the outer gaps become equal. The absolute utility contrast in the midpoint construction then tends to zero, so maximizing the threshold alone is a poor criterion for experiment design. No claim is made for unequal scene weights or natural lexical acquisition.

# RC99 — comparison with costly feature acquisition

The general adaptive feature-acquisition and stopping framework is established (e.g. Ji & Carin, 2007; IJCAI 2026 survey). The candidate contribution is the strict all-optima architecture phase under a reusable Boolean inventory constraint, independent public price and first-free/paid-continuation policy, not the general use of costly decision trees. RC99 independently enumerates finite unequal-mass small cases; see [proof audit](RC99_PROOF_AUDIT.md) and [priority audit](PRIORITY_RC99.md). These are synthetic mathematical checks. No external expert has cleared the proof or priority.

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

# RC100 empirical boundary

Reproduced NLI and morphological diagnostics and conditional clustered uncertainty are reported in [RC100 empirical report](EMPIRICAL_RC100.md). Neither corpus measures the experimental cost manipulation, inventory choices and transfer truth judgments that this paper requires. No empirical status upgrade is warranted.

# RC102 — general scene-information bound and its semantic limitation

For $n\le2^m$, finite independent prices strictly inside the score span and off the scores, positive probability in every adjacent gap, and $2\le m\le n-2$, define $\delta=\min_{i,t}p_i\nu(t)|e_i-t|>0$ and $w_{\min}=\min_t\nu(t)$. At $0<\gamma(m-1)<\delta$ all optimal policies have zero gross regret, at least two terminal cells per price and at least three at one price. At $\gamma_{hi}>(e_{max}-e_{min})/4$ every optimum has at most two terminal cells per price. For scene-state identification and posterior return, the low-minus-high gap is at least $(2+w_{\min})p_{\min}-2p_{\max}$, positive at uniform prior and sufficiently near it. The proof and a total-variation bound are in [RC102](rc102/RESEARCH_RC102.md). This does not imply the same order for learning unknown truth functions: the same four-state model supplies an explicit reversal. No empirical lexical emergence claim follows.

## RC103 review addendum — boundary between utility and semantics

The RC102 four-scene phase certificate remains valid for its specified finite normalized model; general all-optima formalization remains incomplete. The RC103 semantic entailment obstruction and explicit examples distinguish truth assessment, pragmatic naturalness and task decisions under a change in cost or physical scope (rc103/SEMANTIC_REVIEW_PL.md). We cannot identify lexical meaning with an optimal action. Independent human tests remain open.

# RC104 — finite-law robustness and strict gap

For a fixed loss in [0,B] and two finite laws P,Q of equal mass, the expectation discrepancy is at most B TV(P,Q), by centering at B/2. It is sharp. A uniform ε perturbation of all admissible policy costs preserves strict exclusion of an architecture whose reference gap exceeds 2ε. This is the formal finite-law component of the perturbation corollary; arbitrary price-law existence, repeated/noisy query policy classes and the linguistic interpretation remain separate. See [RC104](rc104/RESEARCH_RC104.md) §C.

## RC105 independent finite audit

[RC105 §C](rc105/RESEARCH_RC105.md) independently enumerates every normalized low-fee four-scene policy and all balanced label pairs, establishing the joint witness gap 1/12 as maximal in that class. It does not claim optimality across arbitrary scene/price laws or randomized latent policies.

## RC106 exact architecture margins
The low-fee gap against noninjective inventories is 1/72−γ/3; the high-fee gap against non-two-cut inventories is min(γ/3−1/72,1/72). The original conclusion survives common uniform policy perturbations ε with 2ε below the relevant margin, not arbitrary noise or changes in the policy class. [Proof and exact tests](rc106/ROBUSTNESS_RC106.md), §5.

## RC107 formal verification update
The formal architecture margin arguments concern the normalized four-scene bounded-depth model and common uniform perturbations of its policy costs, not arbitrary price measures or inventory families. See [claim-level coverage](rc107/FORMAL_CLOSURE.md) and [CI evidence](VERIFICATION_RC107.md). The general n/continuous-price model and the human interpretation remain separate, as do the [priority boundaries](rc107/PRIORITY_RC107.md).

## RC108 — sharp regret/semantic-identification frontier

The [RC108 theorem](rc108/THEOREMS_RC108.md) identifies the minimal information about a hidden meaning compatible with a budget of gross action regret in arbitrary finite scene laws, including a continuous price extension. It provides a lower bound for adaptive task transcripts but is sharp in an unrestricted stochastic action-channel class, not automatically in the bounded dictionary class. The finite perfect-information value bound is also encoded as a candidate general conditional-law theorem. See [formal scope](rc108/FORMAL_SCOPE_RC108.md).

## RC109 — exact fixed-dictionary feasible region

The [new general variational result](rc109/THEOREMS_RC109.md) characterizes the achievable cost/semantic-TV region for each finite reusable Boolean dictionary with public independent tree randomization. The finite-price region is a weighted Minkowski sum of convex hulls; with bounded arbitrary price laws it is compact, and the exact constrained frontier is the supremum of the integrated finite-tree Lagrangian. Taking the best over fixed dictionaries need not preserve convexity. A four-scene example with p=(1,1,1,2)/5 and two meanings of common base rate 2/5 gives the exact discontinuous frontier V(B)=8/15−12B for B<1/90, and max(0,2/5−12B) thereafter. It is attained by mixtures within two explicit dictionaries; inventory mixtures are excluded. This resolves exact attainment/nonattainment in a nontrivial instance, not a closed-form frontier for all inventory sizes. The general simultaneous task/privacy cut-budget separation is proved for any number of positive-mass ordered scenes. Full measure-theoretic Lean integration and the earlier general all-optima architecture phase remain distinct obligations.


## RC111–RC115 extension

RC112–115: every zero-fee optimal inventory partitions scores into min(n,2^m) nonempty intervals under full adjacent-gap coverage; positive-budget fixed-inventory frontiers have a finite active-face classification, and continuous-price strong duality admits a constructive two-selector proof. Full proof, precise assumptions, remaining formal obligations: [RC111–RC115 supplement](rc115/THEOREMS_RC111_115.md). No independent priority or new human evidence.
