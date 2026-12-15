# RC103 — Generalization, matched exposure, and the semantic boundary

16 December 2026. AI-assisted research draft for independent critical review. This addendum is a mathematical specialization/extension of the earlier models, not evidence that the linguistic mechanism occurs in humans. It keeps all negative results and distinguishes review readiness from proof of priority.

## A. Two dependent paradigm cells: an exact retention law

Let (X,Y) have an arbitrary strictly positive finite joint law π. A learner sees a subset of the two cells, with probabilities c (both), p−c (X only), q−c (Y only), 1−p−q+c (neither). The schedule is independent of the teacher's assignment and observed by the learner. Feasibility is max(0,p+q−1)≤c≤min(p,q). Observations are noiseless and the learner samples the whole pair from the exact posterior under the same π. One generation means one whole training set and one reconstruction, not one observation/session. The resulting operator on L²(π) is

K = c I + (p−c) P_X + (q−c) P_Y + (1−p−q+c) P_0,

where P_X,P_Y are conditional expectation projections and P_0 is expectation under π. This is a weighted heat-bath chain (observed coordinates are the retained coordinates, not updated coordinates). By conditional independence of the teacher and learner given the training data, K is positive self-adjoint and preserves π. The prior need not be the unique limiting law (e.g. c=1 gives identity); use an irreducibility condition when claiming convergence.

**Theorem A (one-step retention of a feature).** For any nonconstant centered real feature f(X), define v=Eπ[f²]>0 and e=Eπ[(Eπ[f|Y])²]. Let η²=e/v. The normalized stationary lag-one autocorrelation of f under the kernel is exactly

R₁ = p + (q−c) η².

Proof: P_X f=f, I f=f, P_0 f=0, and <f,P_Y f>=||P_Y f||² by the conditional expectation identity. Thus <f,Kf>=pv+(q−c)e. Conditional Jensen gives 0≤e≤v, hence 0≤η²≤1. This is valid for categorical cells and arbitrary centered functions, not only binary forms. For q>c the condition R₁≥r is equivalent to η²≥(r−p)/(q−c). If the right side is ≤0 the criterion is automatic; if >1 it is impossible; if q=c, R₁=p independently of generalization. For example p=.1, q=.6, c=.05, target .4 requires η²≥6/11≈.545. No fitted values for human learners are implied.

**Corollary A1 (sharp matched-exposure contrast).** At fixed p,q,η², the maximum difference in R₁ over all joint inclusion probabilities is

[min(p,q)−max(0,p+q−1)] η².

Both endpoints are feasible by the four displayed schedule probabilities. If η²>0 then greater overlap strictly lowers feature retention unless the interval is degenerate. For η²=0 retention is determined entirely by direct exposure. Perfectly known dependence can make the extra joint observation redundant. This does not claim that co-occurrence is detrimental to *discovering* the dependence. Learning π or an unknown inflection class is a different hierarchical problem.

**Theorem B (binary multigeneration witness).** Specialize to fair signs (X,Y), π(x,y)=(1+ρxy)/4 with |ρ|<1, equal marginals p=q. The functions 1, X+Y, X−Y, XY−ρ form a nonzero orthogonal basis in L²(π). Since E[X|Y]=ρY and E[Y|X]=ρX, their K-eigenvalues are respectively 1, λ₊=p+(p−c)ρ, λ₋=p−(p−c)ρ, c. Indeed P_X,P_Y and P_0 annihilate XY−ρ; applying K to the two signs gives KX=pX+(p−c)ρY and KY=(p−c)ρX+pY. Direct orthogonality and norms 2(1±ρ) follow from E[X]=E[Y]=0, E[XY]=ρ, X²=Y²=1. Hence for integer t≥1,

Eπ[X₀ X_t] = (1+ρ) λ₊^t/2 + (1−ρ) λ₋^t/2.

For fair signs the probability that X_t=X₀ under stationary initialization is (1+this autocorrelation)/2, not the autocorrelation itself. For ρ>0, decreasing c increases persistence of the shared mode and decreases persistence of the difference and interaction modes. This establishes a competing effect, not a universal ordering of whole-language fidelity. For ρ=0, individual retention is p^t and interaction retention is c^t, matching the independent-feature model. At |ρ|=1 the basis degenerates; do not extend the four-dimensional statement without a support reduction. A nonstationary initial distribution requires its own calculation.

### Scientific scope and experimental translation

The full training set is the unit of exposure. Use an artificial two-cell paradigm in which familiarization first establishes a cue dependence (independently estimate it on held-out items). Compare low/high overlap schedules at fixed direct and indirect exposure, token count, target frequency, time and labels. For equal expected token count, the four possible masks have identical marginal counts; variance in per-participant token count can differ, so use filler items or constrained assignment across a block and rederive the actual exposure law. Distinguish known dependence from learning an unknown dependence; the latter may benefit from joint exposure. Measure target retention and the shared-vs-interaction contrast separately. A natural-language example is predicting an unseen case form from another form of the same noun, e.g. Polish `kot`/`kota`/`kotu` or German plural `Kinder`/`Kindern`. Examples are illustrative, not corpus observations and not claims about the true generative model of these languages.

Classical antecedents: Griffiths & Kalish 2007 (doi:10.1080/15326900701326576); Dyer, Greenhill & Ullrich 2014 (doi:10.1016/j.laa.2014.04.018); Liu, Wong & Kong 1995 (https://academic.oup.com/jrsssb/article/57/1/157/7035881); Qin & Jones 2022 (https://arxiv.org/abs/2006.14801); Qin 2024 (https://arxiv.org/abs/2201.12500). The operator decomposition and spectral method are classical. The retention formula is an explicit application with a linguistically motivated estimand and matched schedule contrast; independent priority not established. Closely related paradigm-cell filling work: Ackerman & Malouf 2013 (https://www.cambridge.org/core/journals/language/article/abs/morphological-organization-the-low-conditional-entropy-conjecture/932040E0EAA579CF887C128732E88DDB) and *The natural stability of autonomous morphology* (doi:10.1007/s11525-024-09433-y). These works prevent claiming a new general explanation of morphological stability. Information bottleneck/evolutionary imitation is a competing mechanism, not the same fixed-prior learner (Imel et al. 2026, https://arxiv.org/abs/2603.15903).

## B. Semantic entailment is a genuine boundary, not a special case to conceal

Let μ be a positive finite scene law, Q a common stochastic observation channel, b,d:X→[0,1] truth-label probabilities (deterministic truth functions are the {0,1} case). For hypothesis b the joint observation law on (y,truth) is L_b(y,1)=Σ_x μ_x Q(y|x)b_x and L_b(y,0)=Σ_x μ_x Q(y|x)(1−b_x). If b≤d pointwise (entailment for deterministic truth), then

TV(L_b,L_d) = Σ_x μ_x(d_x−b_x).

Proof: the difference of true-label masses is nonnegative in every output; the false-label difference is its negative. Sum the absolute differences, cancel the factor 1/2, and use row normalization of Q. Thus varying only a common scene channel cannot change one-trial TV for nested truth labels. Equal base rates plus nesting imply equality on every positive-mass scene. For uniform prior on the two meaning hypotheses, the one-trial optimal error is [1−TV]/2. This rules out directly applying the fair-label matched-BSC construction to strict entailment pairs. It does NOT imply equal multi-trial information, equal human error, or invariance when the truth labels are withheld.

Positive-only counterpoint: for nested true-event sets E⊂F with μ(E)>0, fully observing scenes drawn conditional on truth gives TV(μ(.|E),μ(.|F))=1−μ(E)/μ(F). A constant scene channel reduces that TV to zero. Proof: on E the signed difference is nonnegative and its mass is 1−μ(E)/μ(F); on F\E it is negative with the same absolute mass. This is a distinct learning protocol. Do not mix positive examples and explicit truth labels. Semantic diagnostics in `SEMANTIC_REVIEW_PL.md` operationalize the distinction and include contradiction vs pragmatic infelicity.

## C. Blackwell equivalence: explicit inverse rather than matched accuracy

Suppose π_h>0 and each output y of Q has marginal mass w_y, with a category T(y) such that π_h Q(y|h)=w_y P_T(y)(h). Let w_c=Σ_{y:T(y)=c}w_y>0. The coarse channel Q_C(c|h)=Σ_{y:T(y)=c}Q(y|h) is obtained by the deterministic category map. The inverse garbling is R(y|c)=1{T(y)=c} w_y/w_c. It has nonnegative entries and row sum one. Since π_h Q_C(c|h)=w_c P_c(h), the composition Q_C R recovers Q exactly, independent of h. Thus two finite experiments with identical posterior distributions under a common strictly positive prior have a common equivalent posterior-category experiment. This is standard Blackwell sufficiency; the value here is enforcing that equality rather than equating scalar predictive accuracies.

For the actual RC102 A/B optimal trees, the known-label channels reduce to erasure with reveal probability 1/2 for b1 and 1/3 for b2, across arms. `verify.py` builds conditional likelihood matrices from the partitions, constructs each forward category map and inverse stochastic matrix, and checks exact reconstruction for both arms and both labels. The unknown-meaning difference remains M_B−M_A=C_B−C_A=1/12. The generic inverse construction is formalized in `Formal/Review.lean`; its witness instantiation is verified by exact rational Python and the RC102 mechanical partition/count proofs, not a single combined Lean theorem of Blackwell equivalence.

## D. Verification and limitations

`Formal/Paradigm.lean` derives the categorical conditional mean, schedule feasibility, variance inequality, exact retention identity, threshold and monotonicity, plus shared/difference coefficient eigen identities. Its action is the explicitly constructed posterior-mean mixture for a centered cell feature, not a formalization of arbitrary full-language posterior dynamics; the binary spectral basis and t-step formula have mathematical proof and independent exact matrix tests. `Formal/Review.lean` proves the nested truth-labelled TV theorem and posterior-category reconstruction. `verify.py` constructs actual stochastic matrices independently, tests 120 categorical joint laws (2–4 values per cell), 45 binary schedules at eight horizons, 200 nested-label channels and four erasure equivalence instances: 2,270 exact assertions. No statistical sampling claims follow from the synthetic tests. See `VERIFICATION_RC103.md` for the precise compiled commit. The broad feasibility, full Walsh/finite-field norm, arbitrary-n continuous-price tree, and stationary-existence formalization gaps remain in the coverage ledger. Independent priority review, ethics, calibration and actual participant data remain open.
