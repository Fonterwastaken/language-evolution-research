# RC104 — separating learning protocols, learning dependencies, and robust decision architectures

16 December 2026 | Konrad Spyrka | AI-assisted theoretical research draft. This addendum supplies precise results and counterexamples, not human data, proof of scientific priority, or a new general theory of language. Formal statements are candidates until the corresponding CI compiler and axiom audit is observed.

## A. Exact learning curves for nested (and arbitrary deterministic) truth labels

Let X be finite with probability law μ, b,d:X→{0,1} be two deterministic truth functions, and I have a fair binary prior. A trial draws a fresh X independently of I, then reveals a scene transcript Y from a common stochastic Q(y|x) and the true label b(X) or d(X). Trials are independent conditional on I. Let D=μ{b≠d}, α=E b, β=E d. Let E_n(Q) denote the equal-prior optimal n-trial error.

**Theorem A.** For all integers n≥0,

    (1−D)^n/2 ≤ E_n(Q) ≤ (1/2) Σ_{k=0}^n binom(n,k) min{α^k(1−α)^(n−k), β^k(1−β)^(n−k)}.

The bounds are exact and attained by full scene observation and a constant scene channel, respectively. All intermediate values are attainable by the common erasure/reveal channel (the observer sees X with probability r, and a distinct erasure otherwise). For n=0 use probability of the empty sequence one, including degenerate Bernoulli laws.

Proof. In the full channel the likelihood of each (x,label) is μ(x) if its truth function agrees with the label and zero otherwise. For an ordered sample of n such observations, the two likelihoods agree if all scenes belong to {b=d}; otherwise at least one likelihood is zero. Summing their minimum gives (1−D)^n. The Bayes error is half the overlap. Applying Q independently to the observed scene while retaining the truth label is a common stochastic garbling of the full product experiment. For any common stochastic G the sum of min(P,Q) does not increase when going backwards through G: at each output, sum_x G(x,y)min(P(x),Q(x))≤min(sum_x G(x,y)P(x),sum_x G(x,y)Q(x)); sum over y. Discarding all scene transcripts is another common garbling, now from the actual experiment to labels alone. In that experiment k successes is binomial under either hypothesis, giving the displayed upper bound. The reveal channel at r=0,1 gives the two endpoints. For r≤r' with r'>0, further erase a revealed X with probability 1−r/r'; hence error decreases weakly in r. On finite product outcomes the likelihoods are polynomials in r and min is continuous, so every intermediate value is attained. □

For nested labels b≤d, D=β−α and RC103 proved E_1(Q)=(1−D)/2 for *every* Q. This does not extend to n≥2. The exact example X={0,1,2,3} uniform, b=1 only on 3, d=1 on 1,2,3 has α=1/4, β=3/4, D=1/2. Full and constant scene channels both yield E_1=1/4, but E_2=1/8 versus 1/4. At six trials they yield 1/128 versus 53/512. The binary label frequencies remain identical across channels. A one-trial TV invariance is not Blackwell equivalence; product experiments can separate. In particular this repairs any interpretation of RC103 that would claim nesting rules out channel-dependent learning curves. It also shows why learning from positive examples only is a separate experiment.

This is a finite application of classical binary hypothesis testing, sufficiency and data processing. Do not claim a new general statistical theorem. The candidate contribution is the precise protocol distinction and matched-meaning control in the linguistic setting. The exact product likelihood recurrence, full-scene overlap and single-step data processing are encoded in Formal/ReviewClosure.lean. The independent Python verification checks actual products, including random nonnested pairs and garblings; the continuous reveal interpolation is a written proof.

## B. Using a dependency versus discovering a dependency: opposite co-exposure effects

RC103 assumes the joint distribution of paradigm cells is already known. Extend the model by introducing a hidden class H∈{−1,+1} with fair prior, two binary forms X,Y∈{−1,+1}, and conditional law

    P(X=x,Y=y|H=h)=(1+hρxy)/4,  0≤ρ≤1.

Both individual cells are fair in each class. A learner sees a random subset independent of H and forms, with inclusions p,q and joint inclusion c. The *entire training set* is the observation unit; it is a single two-cell item in this simple model. The same schedule and generator are used in each generation conditional on the transmitted class; fresh forms are drawn, and the learner posterior-samples the class. This is a hierarchical model, not the RC103 chain on a fixed pair of forms.

**Theorem B.** The experiment on H is Blackwell equivalent to a binary symmetric observation with correlation ρ revealed with probability c, erased otherwise. For the fair class prior,

    class MAP = (1+cρ)/2,
    one-generation posterior return = (1+cρ²)/2,
    nonconstant eigenvalue = cρ²,
    t-generation return = [1+(cρ²)^t]/2.

Proof. Observing neither or one cell has a likelihood independent of H; the combined probability is 1−c. Observing both reveals the parity S=XY, with law P(S=s|H=h)=(1+hρs)/2. Conditional on the parity, either of its two assignments is equally likely independently of H. Thus one may reconstruct the full transcript from the category (erased, parity+, parity−) with a class-independent conditional law. The parity category posterior is (1±ρ)/2; the erased posterior is 1/2. Bayes MAP and expected posterior collision give the first two formulas, and symmetry gives the 2×2 transition with diagonal C and off-diagonal 1−C. Diagonalizing along constant and sign vectors gives the last two formulas. For c=0 or c=1 omit null categories; the formulas persist. □

For known dependence (RC103) with target sign X and correlation magnitude ρ, η²=ρ² and lag-one retention is p+(q−c)ρ². With unknown class, lag-one class correlation is cρ². At fixed p,q, c therefore has opposite effects in the two models if ρ>0 and the allowed overlap interval is nondegenerate. It is not a contradiction: the transmitted states and estimands are different. Example p=q=1/2, ρ=4/5: moving from c=0 to c=1/2 takes known-feature retention from 0.82 to 0.50 and class retention from 0 to 0.32. The corresponding class return changes from 0.50 to 0.66. A study may test the distinction with separately taught versus withheld class dependencies, matched marginal exposure, and a held-out class diagnostic. Both the known-rule and class arms require calibration; a human effect in one arm does not establish the other. The unknown-class contrast has not been measured in natural language.

This is a standard erasure/BSC posterior calculation in a linguistically motivated hierarchical design. It does not supersede existing work on paradigm-cell filling, learning of morphology, information bottlenecks or Gibbs sampling. The new class likelihood, posterior factorization and diagonal transition are encoded; full transcript-to-category equivalence and multigeneration formula have the proof above and independent exact reconstruction from four masks and actual assignments in verify.py.

## C. Robustness of architecture comparisons (Paper 03)

For finite scene-price space Z, laws P,Q and a fixed admissible policy with total loss 0≤ℓ(z)≤B, equal total probability gives

    |E_P ℓ−E_Q ℓ| = |Σ_z (P(z)−Q(z))(ℓ(z)−B/2)| ≤ B TV(P,Q).

The bound is sharp for ℓ=B on the positive part of P−Q and zero elsewhere. If each policy in two architecture classes changes by at most ε under a common perturbation, their infimal costs each change by at most ε (take infima on each side). A reference gap Δ>2ε therefore excludes the worse architecture from every perturbed optimum. For Paper 03 with normalized scores, nonrepeated queries, and fee γ, B=1+γ(m−1). Coupled bit noise with probability ≤min(1,mδ) of any flip adds B min(1,mδ). If the noisy model has additional information or permits repeated queries, this uniform policy comparison does not apply without a common policy space. The finite expectation inequality and strict gap transfer are formalized; the arbitrary price measure and existence arguments remain analytical. This closes a specific P3 robustness gap, not the arbitrary-n model-level Lean formalization.

## D. What may be sent for critical review

- P1: exact matched-known-label witness, nesting limitation and exact all-horizon bounds; general covariance/LP and independent-label majority construction are written proofs, not fully mechanized. Do not claim equal human effort.
- P2: sharp matched exposure in independent finite model; known versus unknown dependency is now a concrete experimental question. Classical sampler results must be credited. No claim that fixed-prior sampling explains emergence. Full general spectral/coding proofs and stationary series still not mechanically complete.
- P3: normalized four-state exact architecture theorem mechanically verified in RC102, broader theorem written but not fully mechanized. Robustness does not establish natural-language categories.
- Joint: A/B policy witness of 1/12 gap in MAP and posterior return remains strongest finite integration; model-level novelty is a candidate, not independent priority. No participant data or ethics approval. No claim of peer review or endorsement.

The exact verification script tests 5,359 rational assertions: 1,259 product testing, 3,100 latent class, 1,000 robustness. All are synthetic. Current CI and review status are tracked separately.

## Observed verification
The 14 RC104 declarations compiled and passed axiom audit within 137 total declarations. All five code workflows passed; [verification record](../VERIFICATION_RC104.md). The prose-only extensions and scientific priority boundaries remain as stated.
