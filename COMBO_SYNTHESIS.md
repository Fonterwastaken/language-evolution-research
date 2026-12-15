---
title: "Information, lexical economy and transmission"
subtitle: "Integration note, not a fourth independent article"
author: "Konrad Spyrka"
date: "15 December 2026 | RC96 | Research synthesis"
---

# 1. Scope and dependencies

This synthesis connects three distinct formal experiments. Paper 01 separates prediction of a known truth value from identification of the rule. Paper 02 gives exact transient transmission bounds under specified observations and a fixed prior. Paper 03 optimizes reusable binary tests in a physical decision problem. None alone implies that humans use the stated model, that the historical origin of language has been explained, or that a mathematical optimum is reached by cultural selection. The purpose of this note is to specify bridges and the assumptions each needs. It is not a fourth claimed discovery.

| Bridge | Additional requirement | Main consequence |
|---|---|---|
| Observation to acquisition | Specified channel and model class | Identifiability and transfer predictions |
| Score to lexical predicate | Independent prices, locality and ordered scores | Architecture theorem in Paper 03 |
| Predicate to reusable meaning | Context-compatible operations and stable law readout | Contextual quotient and error bound |
| Cost to population frequency | Fitness and transmission bounds | Stochastic count comparison |
| Generalization to grammar | Independently specified representational resources | Conditional productivity, not historical derivation |

# 2. Information acquisition and stable defaults

Let $R$ be a random difference in payoff between action one and action zero, with bounded absolute value, and let $Z$ be an optional observation. A reusable default $q\in\{0,1\}$ can be applied without observing $Z$. Alternatively obtain $Z$ for cost $\gamma$, and then either keep the default or switch at cost $d$. Put $M=\mathbb E[R\mid Z]$, and define $I=\mathbb E R_+-\mathbb E M_+$. Relative to full free information, the optimal loss for this default is exactly

$$I+\min\{A_q,\gamma+B_q\},$$

$$A_q=\mathbb E[((1-2q)M)_+],\quad B_q=\mathbb E\min(d,((1-2q)M)_+).$$

Without observation the default loses $I+A_q$ by the tower property. With observation, the optimal conditional decision pays the smaller of changing the default and retaining it, giving $I+\gamma+B_q$. The formula is exact under this one-optional-observation policy class. It does not derive the lookup fee model of Paper 03 in general.

When context is freely observed, with payoff difference $R_c(x)$ for state $x$ and fixed switch cost $d$, the optimal default at $x$ is one if $\mathbb E_c\operatorname{clip}(R_c(x),-d,d)>0$, zero if negative, either if zero. This follows by subtracting the two expected conditional regret functions. Cost symmetry alone cannot select lexical polarity: complementing every default and correspondingly transforming its use preserves symmetric costs. These default-action models are hypotheses about semantic stability, not definitions of literal linguistic meaning.

# 3. Contextual equivalence and compositional reuse

For a score law $P$ on $[0,1]$ set $F_P(t,d)=\mathbb E_P\operatorname{clip}(E-t,-d,d)$, $t\in[0,1],d>0$. With Kolmogorov distance $K(P,Q)$,

$$\sup_{t,d}\frac{|F_P(t,d)-F_Q(t,d)|}{d}=2K(P,Q).$$

Proof: the clipped expression equals $-d+\int_{t-d}^{t+d}\mathbf1[E>u]du$. Integrate the difference of survival functions to get the upper bound. Let $d$ decrease to zero at common continuity points approximating the supremum of the distribution-function difference, using right continuity at endpoints. Equality follows. Signs alone need not identify the law: the two laws with masses $(.2,.6,.2)$ and $(.4,.2,.4)$ on $(0,.5,1)$ prescribe the same sign at every probe, yet $K=.2$. Both are symmetric around $.5$, and the positive middle mass forces the sign to be positive below the midpoint and negative above it.

Let $S$ be a finite state set, with specified total operations $f:S^r\to S$ and output laws $P_s$. A context $C$ is any composition of unary sections of these operations with fixed other arguments, including identity. All fixed argument states must be admissible. Define

$$\rho(s,t)=\sup_C K(P_{C(s)},P_{C(t)}).$$

This is a pseudometric. Each unary section is nonexpansive because its composition with any context is again a context. Changing one input at a time gives $\rho(f(x),f(y))\le\sum_j\rho(x_j,y_j)$. Thus zero distance defines the coarsest congruence preserving every output law. The quotient is the smallest deterministic code respecting the given operations and readouts: any two states mapped to the same code must remain indistinguishable after all contexts by induction. This is the classical observational congruence idea, not an original automata theorem.

With $N$ states and $r_0$ initial classes of equal output laws, refine each partition by the tuple of classes reached by all unary sections. Each strict refinement adds at least one class. Stability implies full contextual equivalence, so depth $N-r_0$ suffices. The exact metric can instead be computed by search on state pairs. Rounding each state to a representative within $\varepsilon$ in $\rho$ gives error at most $\min(1,v\varepsilon)$ on any term tree of $v$ nodes, by induction using the sum bound. The normalized full-profile error is at most twice that. This is a worst-case bound; it does not guarantee unbounded-depth accuracy. If two states share one code and their exact profiles must both be approximated to $\varepsilon$, triangle inequality gives $\rho(s,t)\le\varepsilon$. Thus a packing of separated states lower-bounds the number of codes.

For quantification, count statistic $T=(|A|,|A\cap B|)$ preserves isolated score laws under the ecological assumptions in Paper 03. It is adequate for all contextual outputs only if $T$-equivalent states are context-equivalent. A deterministic evaluation of the operations directly on $T$ additionally requires $T$-equivalence to be a congruence. For example, two states with identical law may map to distinct laws under one unary operation. This is not a refutation of conservativity; it is a limitation of carrying only count information across arbitrary type-changing operations. Linguistic composition must specify types and admissible contexts.

# 4. A specified population bridge

Let $S$ now be a finite inventory space, with energy $E(s)$ calculated as in Paper 03 and a posterior-sampling transition $K$ under a defined observation channel. One possible dynamics uses a reversible proposal kernel with prior $\pi$ and a Metropolis acceptance step $\min(1,\exp[-\beta(E(s')-E(s))])$. Detailed balance gives stationary mass proportional to $\pi(s)\exp[-\beta E(s)]$. Irreducibility is required for unique stationarity. For any class with every energy at least $g>0$ above the minimum, its mass is at most $\pi(\text{class})\exp(-\beta g)/\pi(\operatorname{argmin}E)$ when the denominator is positive. This is a specified dynamics, not evidence that humans follow Metropolis sampling.

A different finite-population model avoids that acceptance mechanism. Let $G$ be a favored nonempty subset of inventories, with nonempty complement. Teacher fitness is positive, with maximum bad fitness / minimum good fitness at most $r\in(0,1]$. Suppose good teachers produce good learners with probability at least $1-u$, and bad teachers produce them with probability at least $v$, where $0<v\le1-u<1$. Each of $M$ new learners independently chooses a teacher with replacement proportional to fitness, then applies $K$. With $k$ good teachers, the next count stochastically dominates a binomial with success probability

$$f(k)=v+(1-u-v)\frac{k}{k+r(M-k)}.$$

Proof: the probability of choosing a good teacher is at least the fraction in the formula. Apply the two conditional success bounds and use $1-u-v\ge0$. The function $f$ is nondecreasing. Coupling individual Bernoulli draws with common uniforms yields stochastic dominance of the entire count process over the two-type Markov chain with transitions $\mathrm{Bin}(M,f(k))$, initialized at the same or smaller count.

Let $s=f(1)$, $a=(1-s)^M$, $b=1-(1-v)^M$. In any stationary distribution of the full finite model, the zero-count mass $\pi_0$ satisfies $\pi_0 b\le(1-\pi_0)a$ by flow balance. Therefore $\pi_0\le a/(a+b)$ and the expected favored fraction is at least $v+(s-v)b/(a+b)$. Starting positive, the probability of a first extinction within $T$ generations is at most $\min(1,Ta)$ by a union bound; from zero the expected waiting time until positive is at most $1/b$. These statements require the uniform transition and fitness bounds, not a Gibbs stationary law.

If $G$ is the exact minimizer set of Paper 03 and all outsiders have gap $g$, fitness $\exp(-\beta E)$ gives $r=\exp(-\beta g)$. If $G$ instead denotes **all** monotone inventories, the architecture gap between best energies alone does not give the requisite minimum-good fitness comparison. A reset to a prior assigning positive mass to $G$ can ensure $v>0$ but is an additional model choice. This is a conditional, explicit integration of ecological costs and transmission; it does not infer a real learning prior or selection process.

# 5. Boundaries of productivity and hierarchy

On independent fair count-level truth tables, the probability of upward-monotonicity at domain size $n$ is $(n+2)/2^{n+1}$, since exactly $n+2$ of the $2^{n+1}$ bit strings are nondecreasing. If independent across all sizes, global monotonicity has measure zero (already bounded above by each marginal probability). A bounded absolutely continuous selection or likelihood tilt cannot give a null set positive mass. A productive structured prior, representation-changing mutation, or other mechanism is required; selection alone does not supply it. Countable supported hypothesis classes can be identifiable under appropriate observation laws; a finite set of observations cannot guarantee unrestricted extrapolation.

For matching nested dependencies of $k$ types to depth $D$, an exact deterministic one-pass finite-state machine needs $1+\sum_{j=0}^D k^j$ states. Each legal open-stack prefix is distinguished by closing exactly that stack: other prefixes either reject or leave unmatched items; an invalid prefix needs a dead state. A bounded stack attains the bound. The number of states is exponential in depth for $k>1$, but the bit memory needed to represent a stack is only linear in depth. This standard formal-language argument does not prove that natural language must use a particular internal tree architecture. Arbitrary sequential algorithms can serialize trees and reproduce their behavior. The classical lower bound is not claimed as a new theorem of linguistic origins.

# 6. Empirical program and publication status

The three candidate papers support different tests. The first requires calibrated matched prediction and acquisition/transfer. The second requires known teacher, matched observation schedules and distinct novel forms; redundancy and row-span membership must be manipulated separately. The third requires controlled lookup cost and transfer beyond the physical action. A joint study could compare ideal Bayesian, flat, exemplar, adaptive task and stable lexical models under held-out contexts. Ethical approval, power calibration, preregistration, and new participant data have not been obtained.

No theorem here establishes the historical origin of human grammar, the naturalness of the proposed ecology or superiority over competing empirical theories. The narrower formal claims can be reviewed and potentially published without solving those questions. The previously sent notes are archived; no recipient has endorsed these manuscripts in this release.

**Disclosure.** Extensively AI-assisted research synthesis. The named author must independently review it and take responsibility for claims. References to underlying results are in Papers 01–03 and the preserved RC89–92 proofs. Classical tools are acknowledged as such; no separate priority claim is made for this note.

# RC94 supplement: separate dynamics and evidence

The new matched-exposure MAP example (see [transmission note](TRANSMISSION_AND_MAP.md)) exhibits different stationary *class* probabilities under identical priors. Fixed-prior posterior sampling remains stationary at the prior, and converges only under ergodicity. MAP amplification needs a specified structured hypothesis class and individual prior advantage; it is not emergence without inductive assumptions. [Semantic diagnostics](SEMANTIC_DIAGNOSTICS_PL.md) distinguish lexical entailment, presupposition, action and incomplete corpus evidence. These additions tighten the scope of the integrated program rather than claim a new independent paper.


# RC95: empirical checks and remaining bridge

The matched-mask completion analysis on two UniMorph languages and the grouped held-out LingFeatured NLI reanalysis demonstrate feasibility of studying cue combinations in existing annotated resources. They do not measure transmission, semantic acquisition, composition costs or historical origins. Standard rules and independent-evidence models are competitive or superior; the German rule leads, and NLI contradiction recall remains near zero. MAP regularity amplification is now generalized to k rectangles, conditional on a supplied regular class. See [MATHEMATICS](MATHEMATICS.md) and [empirical report](EMPIRICAL_REPORT.md). Keep this document a synthesis, not a fourth discovery. No general empirical superiority or causal identification of the integrated account is established.


# RC96: exact limited integration

Theorem E1 in [RC96 mathematics](MATHEMATICS_RC96.md) now connects P01 and P02 using exactly the same observation experiment and prior: the posterior collision probability α satisfies S²≤α≤S and the induced block transmission kernel has eigenvalue (Bα−1)/(B−1). This is an analytical bridge, not evidence for a common human mechanism. Theorem D3 yields an exact noisy symmetric binary-channel sign contrast for powered posterior choice, and C1 strengthens the architecture phase at continuous price laws. No theorem yet derives the regular subspace from lexical utility or identifies a linguistic population model from data. Keep the ecological, learning and semantic assumptions independent unless separately supported. [RC96 audit](AUDIT_RC96.md), [empirical results](EMPIRICAL_RC96.md), [prospective experiments](EXPERIMENTS_RC96.md).

# RC97: integration boundary

Pairwise cue disagreement now calibrates acquisition, asymmetric channels can reverse the temperature effect, and a four-scene optimal-design theorem calibrates decision costs. None implies an endogenous mapping from a lexical inventory to a learning channel. A unified causal account is not established. See MATHEMATICS_RC97.md.
