# Matched task utility does not identify a meaning-learning experiment

**A self-contained finite theorem for critical review** — Konrad Spyrka, 16 December 2026. AI-assisted research draft. This statement is a candidate contribution, not independently established priority. No participant data. The reviewer can verify it without trusting the corpus analyses or any claim of a general theory of language evolution.

## Theorem (finite controlled separation)

There exist two deterministic task-optimal observation policies using the same two reusable Boolean predicates, with exactly the same expected task payoff and paid-read count, such that:

1. For each of two fixed candidate meanings separately, the experiment of predicting its known truth value from the transcript is Blackwell equivalent across policies.
2. The equal-prior unknown-meaning MAP success and prior-weighted one-step posterior-sampling recovery both differ by exactly 1/12.
3. The acquisition and recovery discrepancies occur throughout an open interval of positive query fees, not solely at a tie in fee parameter.

### Model and exact optimality

There are four equally likely scenes x=0,1,2,3 with scores e=x/3 and three independent equiprobable prices t=1/6,1/2,5/6. An agent activates for payoff e−t or abstains for zero. It can choose an inventory of at most two nonconstant Boolean tests (complements identified). For each price, it can read one test free, then pay γ for a second distinct test if desired, and choose a Bayes-optimal action at each leaf. Loss is relative to free full-scene information plus fees. Fix 0<γ<1/24.

A noninjective inventory gives two distinct scenes the same signature. Some midpoint price lies between their scores, and the loss from at least one of the two states is ≥(1/4)(1/6)=1/24 conditional on this price. Averaging over prices gives ≥1/72. This exceeds γ/3.

An injective inventory uses all four two-bit signatures. Every first read splits the scenes 2+2. At either outer price the unique minority scene has a partner with the opposite optimal action; the gross regret from not splitting this pair is at least 1/24 conditional on price. Splitting costs γ/2. A constant policy has regret at least 1/24. Thus an optimal injective tree incurs ≥γ/2 at each outer price, and ≥0 at the central price. Overall loss is at least γ/3. An inventory with masks 6 (truth on {1,2}) and 12 (truth on {2,3}), with cell partitions below, attains this bound. The same lower bound applies to all deterministic policies; random mixtures cannot improve an average of their costs.

| Price | Policy A terminal partition | Policy B terminal partition |
|---|---|---|
| 1/6 | 0 / 1 / 23 | 0 / 12 / 3 |
| 1/2 | 01 / 23 | 01 / 23 |
| 5/6 | 0 / 12 / 3 | 01 / 2 / 3 |

Each outer-price policy reads one additional bit on exactly the ambiguous pair, revealing both singleton members. The middle price uses mask 12 alone. All terminal cells lie on one side of the price, so gross regret is zero and expected paid reads are 1/3. Thus both attain global optimum γ/3. For each fixed deterministic policy the price and terminal cell determine the actual transcript, including query identities and outcomes.

### Known-meaning Blackwell equivalence

The candidate truth functions are b1=1 on {1,2}, b2=1 on {1,3}, both with fair label priors under the scene law. For each label, the distribution of its posterior truth probability from price and cell is:

| Label | Posterior 0 mass | Posterior 1/2 mass | Posterior 1 mass |
|---|---:|---:|---:|
| b1, both policies | 1/4 | 1/2 | 1/4 |
| b2, both policies | 1/6 | 2/3 | 1/6 |

These probabilities are obtained by summing the cell sizes over the 12 equally likely price/scene combinations. Within each of the three posterior categories the conditional distribution of the original transcript is independent of the true binary label (Bayes factorization). Therefore deterministic coarsening to the posterior category, followed by resampling a transcript according to its marginal probability within that category, reconstructs the original experiment. Both arms are Blackwell equivalent to an erasure experiment for each known label; their reveal probabilities are 1/2 and 1/3, respectively. Matching is across arms for each label, not a common BSC across both labels.

### Unknown-meaning experiment

Now draw an unknown meaning I∈{1,2} with fair prior, independently of scenes/prices. Observe the actual transcript together with the truth label b_I(x). For each terminal cell D, define the two likelihood counts c_i(D,1)=|D∩b_i^{-1}(1)| and c_i(D,0)=|D\b_i^{-1}(1)|. A transcript/label outcome has likelihood c_i/12 under meaning i. Therefore the success of MAP identification is M=Σ max(c1,c2)/24. The posterior-sampling kernel K(i,j)=Σ_y Q(y|i)Pr(j|y) has uniform stationary prior; average diagonal recovery is C=Σ(c1²+c2²)/(24(c1+c2)), omitting zero denominators. These expressions follow by Bayes' formula, not a learning-rate approximation.

The nonzero pairs (c1,c2) and multiplicities are:

| Counts | Policy A | Policy B |
|---|---:|---:|
| (0, 1) | 2 | 4 |
| (1, 0) | 1 | 3 |
| (1, 1) | 9 | 7 |
| (2, 1) | 1 | 1 |

The pairs sum to 12 in each hypothesis. Direct summation gives M_A=7/12, M_B=2/3; C_A=41/72, C_B=47/72. Both differences are 1/12. The two-state kernel is symmetric and stochastic, so its nonconstant eigenvalue is 2C−1, respectively 5/36 and 11/36. Under stationary initialization, t-step recovery is [1+(2C−1)^t]/2. This concludes the finite theorem. □

### Interpretation and review request

The result does not say all properties of known meanings are psychologically matched; Blackwell equivalence matches the value of ideal statistical decisions. It does not derive actual language evolution. The same task payoff, inventory, scene-level information and known-label experiments can hide a difference in unknown-rule acquisition and posterior sampling. The distinction between fixed-state and meaning-hypothesis channels is substantive. The conditional construction is an application of ordinary Bayes decision theory, Blackwell equivalence and costly tests, not a new general principle of information theory.

Please check (a) the decision-tree optimality for every positive γ<1/24, (b) the exact likelihood counts and reverse garblings, (c) the closest precedent in joint posterior feasibility, matched experiments and feature acquisition. A counterexample to any part invalidates that claim; a prior theorem implying the result changes the novelty assessment. The full model phase and count derivation are in `Formal/FourScene.lean` and `Formal/Semantic.lean`; generic inverse construction in `Formal/Review.lean`; actual checks in `rc102/verify.py`, `rc103/verify.py`. The exact coverage and CI commits are in `VERIFICATION_RC102.md` and `VERIFICATION_RC103.md`.
