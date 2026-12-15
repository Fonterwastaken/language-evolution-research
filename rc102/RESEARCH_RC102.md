# RC102 — from task-optimal transcripts to meaning acquisition and transmission

Status: mathematical derivations and exact synthetic checks; priority and independent review remain open. The new Lean module is a candidate until a specific CI run compiles and audits it. No participant observations. Preserve RC101's scene-state results but do not confuse them with meaning-hypothesis results.

## 1. Correct model of a meaning hypothesis

Let X be a finite scene space with law μ; I a finite set of candidate meanings with independent positive prior π; B the truth-label alphabet; b_i:X→B the truth function for candidate i. A task-optimal policy with cost γ produces the public transcript Y (including price and queried predicate identities/outcomes). Write Qγ(y|x) for this scene channel. A labelled learning observation has likelihood

    Aγ(y,b|i) = Σ_x μ(x) Qγ(y|x) 1{b_i(x)=b}.

It is stochastic because summing over b and y yields 1. This is the actual observation model of Paper 01 (one trial, then independent products for multiple labelled trials), unlike the scene-state inference in RC101. Use Aγ as teacher likelihood and exact posterior sampling on I to obtain the Paper 02-style Markov kernel. The underlying scene law, truth functions, prior, and transcript protocol are fixed across arms. This is an explicit new model assumption: it does not assert that a human stores a complete transcript, learns by posterior sampling, or transmits an entire lexical inventory.

For arbitrary finite channel Q and prior π, put w_y=Σ_i π_i Q(y|i)>0 and p_y(i)=π_i Q(y|i)/w_y (discard null columns). The kernel K(i,j)=Σ_y Q(y|i)p_y(j) is stochastic. Detailed balance π_i K(i,j)=Σ_y w_y p_y(i)p_y(j) proves stationarity. Its weighted bilinear form is Σ_y w_y E[f|y]E[g|y], so it is self-adjoint positive semidefinite. The prior-weighted one-step return C=Σ_i π_i K(i,i)=Σ_y w_y Σ_i p_y(i)^2. MAP M=Σ_y w_y max_i p_y(i).

If Q' is obtained by a stochastic garbling G independent of the hidden hypothesis, the joint mass w_y G(z|y) gives

    ⟨f,(K−K')f⟩_π = Σ_y,z w_y G(z|y) (E[f|y]−E[f|z])² ≥ 0.

This follows from the actual coarse posterior: w'_z p'_z(i)=Σ_y w_y G(z|y)p_y(i). Applying to indicators and summing proves C−C'=Σ_y,z w_y G(z|y) ||p_y−p'_z||²; Jensen on max gives M≥M'. Equality in C occurs iff the fine posterior is coarse-measurable. Garbling the scene transcript while retaining the truth label commutes with the lift to A: expand the two finite sums and exchange them. Consequently a Blackwell ordering of scene transcripts suffices for joint ordering on meaning hypotheses. Fee ordering itself does not imply Blackwell ordering. Neither task utility nor scene-state trace identifies A.

For a uniform hypothesis prior, prior-weighted t-step return is tr(K^t)/|I|. Loewner order for these positive self-adjoint kernels implies componentwise ordered eigenvalues by the min-max principle, hence ordered trace of positive integer powers. This does NOT imply Loewner order of powers for noncommuting kernels, or pointwise return ordering for arbitrary prior/initial state.

## 2. A matched-known-meaning witness and an impossibility result

Use RC101's exact four-state task: equal scene probabilities, scores (0,1/3,2/3,1), independent prices (1/6,1/2,5/6) each with probability 1/3, two predicates, free first query and fee γ thereafter. The two candidate Boolean meanings are b1=1{scene in {1,2}} (mask 6) and b2=1{scene in {1,3}} (mask 10), equally likely, with balanced true/false labels under μ. Both low-fee policies below use the SAME optimal inventory, masks (6,12). They are implementable: each singleton/pair partition is obtained by first querying an inventory bit and, where needed, the other bit. The terminal partitions (at the three prices respectively) are

| policy | first price | central price | third price |
|---|---|---|---|
| A | 0 / 1 / 23 | 01 / 23 | 0 / 12 / 3 |
| B | 0 / 12 / 3 | 01 / 23 | 01 / 2 / 3 |
| H | 0 / 123 | 012 / 3 | 012 / 3 |

A and B have zero gross regret and expected paid reads 1/3; by RC101's phase proof both are optimal for every 0<γ<1/24. H uses cuts (8,14), no paid reads, and regret 1/72, optimal for every γ>1/24. At the middle price H uses the high cut, not the ideal middle cut, with optimal tie action. In all three cases the price plus cell identifies the transcript for the chosen deterministic policy.

For each known label in A and B the posterior distribution is identical across arms. For b1 it assigns mass 1/4 to each of posterior values 0 and 1 and 1/2 to 1/2; for b2 those masses are 1/6, 1/6, 2/3. These are Blackwell-equivalent binary erasure experiments with reveal probabilities 1/2 and 1/3, respectively: map the transcript to its posterior category; conditional resampling within that category is independent of the binary label. These known-meaning channels are matched across the policies, NOT matched to the common nontrivial BSC assumption of Paper 01 Theorems 1–2. The witness is a related but distinct experiment.

For the unknown meaning, define counts c_i(y,b) of the 12 equiprobable scene/price trials producing (y,b) when meaning i is true. Its likelihood is c_i/12. For equal meaning priors, M=Σ max(c_1,c_2)/24 and C=Σ (c_1²+c_2²)/(24(c_1+c_2)), omitting zero columns. Direct summation gives:

| policy | scene MAP/return | meaning MAP | meaning return | nonconstant eigenvalue of meaning K |
|---|---:|---:|---:|---:|
| A | 2/3 | 7/12 | 41/72 | 5/36 |
| B | 2/3 | 2/3 | 47/72 | 11/36 |
| H | 1/2 | 2/3 | 11/18 | 2/9 |

For a two-state uniform-prior posterior kernel, symmetry and stochasticity force K=[[C,1−C],[1−C,C]], eigenvalue 2C−1, and t-step return (1+(2C−1)^t)/2. A versus B thus differs by exactly 1/12 in both one-trial MAP and posterior return, despite equal task utility, equal inventory, equal number of queries in expectation, equal scene-return and matched known-label experiments. H versus A reverses the scene-order implication: more costly information acquisition reduces scene MAP/return by 1/6, but raises meaning MAP by 1/12 and return by 1/24. This refutes any general rule identifying those quantities. The old RC101 state-only discontinuity is not a language learning phase theorem. This is the central new contribution; priority not established.

`verify.py` reconstructs all counts from the partitions and truth functions, checks implementability/optimality using the independent RC101 tree enumerator, and tests the actual channel kernels. Formal/Semantic.lean proves arithmetic for the displayed count arrays; it does not yet mechanically derive the arrays from adaptive trees or prove Blackwell equivalence. Formal/Channel.lean attempts model-level finite Bayes and garbling identities, separately from the tree optimum proof.

## 3. General scene-information gap: n states and unequal probabilities

Let n≥4, 2≤m≤n−2, n≤2^m, strictly increasing scores e_i∈[0,1], positive scene probabilities p_i, finite independent price law ν supported strictly inside the score span and off the scores, with positive mass in every adjacent gap. Define δ=min_{i,t} p_i ν(t)|e_i−t|>0, w_min=min_t ν(t)>0. Consider 0<γ(m−1)<δ and γ_hi>(e_max−e_min)/4. No zero-fee or critical-fee claim here.

An injective m-bit inventory exists (use any injection into {0,1}^m, dropping constant/duplicate bits if needed), so querying all bits achieves zero decision regret with cost ≤γ(m−1)<δ. Every deterministic policy with positive gross regret misclassifies at least one state-price atom, incurring at least δ. Thus all low-fee optima have zero gross regret. Each price has both positive and negative activation-payoff states, so zero regret requires ≥2 nonempty terminal cells at every price. If all prices use at most one useful read, a single-read zero-regret policy must query the precise threshold cut for that price (up to complement); the n−1 distinct adjacent cuts cannot fit in m predicates. At least one price therefore requires an additional useful paid read and has ≥3 cells. Redundant paid queries are strictly dominated for positive fee; a redundant free root followed by a useful paid query is dominated by moving the useful query to the root. Hence the expected number of cells is at least 2+w_min. At γ_hi the perfect-information gain bound B from Paper 03 strictly dominates any paid continuation, so all optima have at most 2 cells at every price. The argument applies to deterministic policies; randomization with observed seed averages the bounds.

For a price-conditional cell D, the deterministic-transcript contribution to MAP success is max_{i∈D} p_i, and to posterior return is Σ_{i∈D}p_i²/Σ_{i∈D}p_i. Both are between p_min and p_max, the smallest and largest prior probabilities. Consequently both low-minus-high differences are at least

    (2+w_min)p_min − 2p_max.

For uniform p this is w_min/n>0. For sufficiently balanced nonuniform priors the same strict separation holds. No claim for general skew priors, n>2^m, price laws with exterior support, or the whole low-fee range. This theorem concerns scene-state hypotheses, not labelled meanings (Section 2 disproves that inference). It is a real extension of RC101's four-state example, not a proof of full cultural language emergence.

A second bound uses total variation distance d of p from the uniform prior u. For a fixed deterministic partition, MAP as an optimum of success probabilities of rules is 1-Lipschitz in TV. For posterior return, on each nonempty cell F(a)=Σ a_i²/Σ a_i has derivatives 2r_i−Σ r_j² with r_i=a_i/Σa_j, all in [−1,1] since 2r_i−r_i²≤1 and Σr_j²≤1. Along the positive line segment between p and u this yields |C(p)−C(u)|≤Σ|p_i−u_i|=2d. Average over prices. As the cell-count bounds apply to every eligible low/high policy, gaps ≥w_min/n−2d (MAP) and ≥w_min/n−4d (return) follow even when optimal policies differ with p.

## 4. Stationary existence/uniqueness: close the mathematical gap in Paper 02 RC97A

For full-support finite teacher L and normalized nonnegative learner T, choose any supported output y0 and ε=min_i L(y0|i)>0. Let r(j)=T(j|y0). Then K(i,j)=Σ_y L(y|i)T(j|y)≥εr(j). If ε=1 all rows equal r. Otherwise K=ερ+(1−ε)J with ρ the identical-row kernel r and J stochastic. For any signed zero-mass row d, dK=(1−ε)dJ, and ||dJ||_1≤||d||_1 by the triangle inequality and row sums. The stationary law is explicitly p=ε Σ_{k≥0}(1−ε)^k rJ^k; the series converges coordinatewise absolutely, is nonnegative, has mass one, and pK=p by shifting the series. Contraction makes this law unique and gives ||qK^t−p||_1≤(1−ε)^t||q−p||_1. It also gives geometric convergence from every initial distribution even if some columns are inaccessible. The prior RC97A support and MAP threshold proof then applies to this unique law, using full support and uniform positive tie selection. No unproved ergodicity premise is required in the mathematical theorem. The Lean candidate proves the finite contraction, conditional uniqueness and channel minorization; convergence and existence via series are still unencoded. Classical Doeblin argument, not a novelty claim.

## 5. Priority boundary and research design

General Blackwell ordering, posterior augmentation and Doeblin contraction are classical. Closely related work already connects efficient semantic systems and cultural learning: Mollica & Zaslavsky, *Information-theoretic and machine learning methods for semantic categorization* (2025), https://doi.org/10.1093/oxfordhb/9780192886491.013.21; *Cultural evolution via iterated learning and communication explains efficient color naming systems*, https://academic.oup.com/jole/article/9/1-2/49/7907230; *Communication and learning pressures result in clustered lexicons*, https://escholarship.org/uc/item/151846xb; *Trading off Utility, Informativeness, and Complexity in Emergent Communication* (NeurIPS 2022), https://proceedings.neurips.cc/paper_files/paper/2022/hash/8bb5f66371c7e4cbf6c223162c62c0f4-Abstract-Conference.html; Liu, Wong & Kong (1994), https://doi.org/10.1093/biomet/81.1.27. Search of titles/abstracts and available article sections is nonexhaustive; the new witness must be compared with full literature, not represented as a first general link between utility, learning and language evolution. See preregistration draft for tests that distinguish the models. The three historical empirical reanalyses remain exploratory/indirect.

## 6. Independent larger-state exhaustive checks

`scene_general.py` evaluates every inventory of size at most m modulo complements, using a distinct exact integer-cost dynamic program tracking all optimal tree ties. It checks n=4,5,6, uniform and unequal scene priors, at the guaranteed low-fee and high-fee endpoints in §3. For n=5 uniform, the worst low optimum has return 1/2 and the best high optimum 2/5; for n=6 uniform these are 7/15 and 1/3. At weights (10,10,10,10,11), the corresponding return is 33277/66402 versus 26977/66402 (gap 6300/66402), and MAP gap is 5/51. At highly skew weights (1,1,1,1,20) the general sufficient inequality is vacuous; the script does not infer a universal positive gap from that condition. These are exact synthetic checks, not participant data. Results are in `scene_general_results.json`.

## 7. Full bounded-tree finite model formalization (candidate)

`Formal/FourScene.lean` defines all legal useful nonrepeated deterministic query trees of depth at most two, proves equivalence with its recursive enumerator, represents all 29 inventories modulo complements, and computes scaled integer regret, paid-read count and terminal cells for each triple of price-contingent trees. Its finite decision-tree phase check is not a stipulated payoff frontier: every legal policy maps to an enumerated row, and every enumerated tree satisfies the recursive legality predicate. For positive real γ<1/24 all optimal rows have zero regret, four paid-state counts, eight terminal cells and an injective non-cut inventory; for γ>1/24 all have one regret unit, zero paid reads, five or six cells and a two-cut inventory. Explicit witnesses prove attainment and coexistence at γ=1/24. The exact A/B/H trees are linked to the observed partitions and hence to the semantic counts in `Formal/Semantic.lean`. Scope: normalized four-state masks, noiseless observations, independent uniform midpoint prices, deterministic nonredundant policies, Bayes-optimal leaf actions. The extension to arbitrary n and price measures and the proof of general linguistic interpretation remain separate, not mechanized here. Independent Python rechecked 3,477 distinct policy-stat/partition combinations (some tree orders can duplicate those combinations). The Lean module requires observed build and axiom audit before any certification claim.

## 8. Observed verification
The candidate modules in §§2,4,7 compiled and passed the axiom audit at the commit in `VERIFICATION_RC102.md` (104 declarations). §7 now mechanically links the actual witness trees to semantic partition counts; this supersedes the earlier candidate caveats for that finite linkage. The Blackwell comparison at the witness level is a prose proof based on the equal posterior erasure distributions; general model limitations remain. The exact and raw-data workflows also passed. Fresh real-data retraining results are reported separately in `rc102/EMPIRICAL_RETRAIN.md`.
