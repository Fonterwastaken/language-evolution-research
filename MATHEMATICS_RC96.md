# RC96 — proofs extending all three manuscripts
15 December 2026. AI-assisted; analytical proofs plus independent-in-implementation finite checks, not external peer review or Lean certification.

## A. Cultural transmission: arbitrary binary linear regularity class, exact MAP quotient

Let V=F_2^n and C a proper linear subspace (an affine translate can be reduced to this case). Assign positive prior weight c to each state of C and h to each state of its complement, with R=c/h>1. A teacher x is observed through a state-independent random coordinate mask S with law μ; conditional on S, y=x|S+N, where N has independent bit flips with correctness q∈(1/2,1). Learner samples uniformly among MAP maximizers on the full V. Put r=q/(1-q)>1. Write W=V/C, C_S=projection_S C, W_S=F_2^S/C_S, and φ_S:W→W_S for the induced surjective map. Write w=[x]∈W and z=[y]∈W_S. Let d_S(z) be the minimum Hamming weight in the coset z, and M_S(z) the number of minimum-weight vectors in that coset. Define K_S=|C∩ker projection_S| and J_S=2^(n−|S|).

**Theorem A1 (all prior ratios, exact finite chain).** The probability of a regular output conditional on z is

- τ_S(0)=1;
- for z≠0, τ_S(z)=1 if R>r^d, 0 if R<r^d, and M_S(z)K_S/[M_S(z)K_S+J_S] at equality.

The full quotient process is a Markov chain with exact transition

P(w,w')=Σ_S μ(S) Σ_z Pr([N]=z−φ_S(w)) [τ_S(z) 1{w'=0}+(1−τ_S(z)) 1{φ_S(w')=z}/|ker φ_S|].

Proof. In consistent data z=0 a regular exact match exists; its prior exceeds any irregular prior and no likelihood exceeds the exact-match likelihood. For z≠0 all J_S exact completions are irregular. The best regular hypothesis disagrees in exactly d coordinates; the number of such regular hypotheses is M_S(z) times K_S (each nearest projected word lifts to K_S codewords). The best regular/irregular posterior ratio is R r^(−d). These are the only classes of maximizers; within them the posterior weight is identical. When the irregular choice occurs it is uniform over all full completions of y. Every quotient coset in the fiber of φ_S over z has exactly K_S completions of y: start from one completion in that coset and translate by C∩ker projection_S. Thus the quotient output is uniform on the fiber. Teacher projection modulo C_S equals φ_S(w); the noise coset distribution depends on S only. Summing proves the formula and strong lumpability with respect to the quotient. □

**Corollary A2 (unique stationary law and exact mass).** Write the quotient matrix in blocks P=[[1−a1,a],[b,Q]], where a is a row vector and Q the nonzero-to-nonzero submatrix. The unique stationary regular mass is

p*=1/[1+a(I−Q)^(-1)1].

Proof. The observation channel has strictly positive probability for every word for every mask with positive mass. Every possible output under any one of these words is reachable from every teacher. Thus the full state chain has one closed class consisting of the union of possible outputs, with positive transitions between each pair in that class. All regular states belong to it (observe their projections). It is irreducible and aperiodic there and all other states are transient. In particular P(w,0)>0 for each quotient state. With finitely many states, max row sum of Q is strictly below one (if no nonzero states, the statement is immediate). Hence the inverse equals Σ_{j≥0}Q^j. Stationary balance on nonzero states gives π_nonzero=p* a+π_nonzero Q, then normalize. The full stationary law is invariant under translation by C (the full kernel is equivariant and stationary law unique), hence uniform within each coset. □

**Corollary A3 (exact condition for complete regularization).** Let D=max_{S:μ(S)>0} max_z d_S(z), the largest covering radius of the projected code over supported masks. Then p*=1 iff R>r^D. In particular when 1<R<r, complete regularization occurs iff every supported mask projects C onto all its coordinates. If equality R=r^D with D>0, the tie has positive irregular probability, so p*<1. Proof: all observations have positive probability from 0, so a=0 iff τ_S(z)=1 for every supported S and every z. Apply A1 and A2. The D=0 case is automatically satisfied by R>1. □

**Corollary A4 (monotonicity and discontinuous phase boundaries).** With q and μ fixed, p* is nondecreasing in R>1. It is constant on every open interval between the finitely many thresholds r^j (1≤j≤D), and strictly increases from below to the tie and from the tie to above at any threshold attained as d_S(z)>0 for a supported mask. Indeed as R increases each τ increases weakly, so a and Q decrease entrywise. The nonnegative series in A2 decreases weakly, and if a strictly decreases in any coordinate its j=0 term strictly decreases. At any attained threshold, at least one z≠0 changes τ and has positive probability from 0, causing strict reduction in a1. No claim is made for alternative tie policies or nonuniform within-class priors.

**Corollary A5 (matched-exposure reset mixing).** Let μ_0 be a schedule supported on masks surjective on C and μ_1 arbitrary. Suppose both have identical marginal coordinate inclusion probabilities (and, if relevant, the same fixed budget). The interpolation μ_η=(1−η)μ_1+ημ_0 preserves these constraints. Put a,Q for μ_1. Then

p*(η)=[1+Σ_{j≥0}(1−η)^(j+1) a Q^j 1]^(-1).

This is strictly increasing on [0,1] if a1>0, and otherwise identically 1. This follows since μ_0 sends the quotient deterministically to 0; a_η=(1−η)a and Q_η=(1−η)Q. The first nonconstant term suffices for strictness. This is a graded intervention on joint exposure, not a new claim about the prior stationarity of posterior sampling. For the RC95 rectangles, set a0=ζ(1−τ), b0=1−(1−τ)[ζ+(1−2ζ)(k+1)/(2k)]. The two-class formula becomes p*(η)=[b0+η(1−b0)]/[b0+η(1−b0)+(1−η)a0], because mixing in the forest does not change the conditional distribution of irregular outputs. It recovers RC95 at η=0. The regular class is assumed, not explained without inductive bias.

Priority boundary: MAP iterated learning / stochastic EM and bottleneck amplification are known (Griffiths & Kalish 2007, https://doi.org/10.1080/15326900701326576; review https://pmc.ncbi.nlm.nih.gov/articles/PMC5325872/). Syndrome/covering-radius decoding and the stationary block inverse are standard tools. The candidate contribution is the exact full-law quotient, covering criterion and matched-marginal reset/ratio comparisons in this specific learning model. No exhaustive equivalent-result clearance.

## B. Semantic identification: exact multiway law, and what is not new

Use the independent-block majority construction in Paper 01 at a fixed feasible positive θ. There are B equal-size blocks of m hypotheses, and N=Bm. Let A=(1+θ)/2. Choose a uniformly random true hypothesis I; let J be its block. Each labelled trial supplies all independent fair block cues and the binary label. The joint law under J is exactly a BSC(A) between cue J and label; irrelevant cues are independent fair even conditional on the label and cue J. The observed per-block agreement count S_j is sufficient for ML. Conditional on the true block, T=S_J~Bin(L,A) and the other B−1 counts are mutually independent Bin(L,1/2), independent of T. Thus the entire identification experiment is equivalent for decision purposes to iid random codebook transmission through a BSC. Hypotheses inside a block are never distinguishable.

**Proposition B1 (exact success).** For k∈{0,…,L}, put u_k=Pr(Bin(L,1/2)<k), v_k=Pr(Bin(L,1/2)=k). For uniform true blocks and randomized ML ties,

S_B(L)=Σ_k Pr(T=k) Σ_{j=0}^{B−1} binom(B−1,j) v_k^j u_k^(B−1−j)/(j+1)
      =Σ_k Pr(T=k) [(u_k+v_k)^B−u_k^B]/(B v_k).

Individual-hypothesis success is S_B(L)/m. Proof: success requires no competing count above k; exactly j ties occurs with the multinomial probability in the inner sum; conditional success is 1/(j+1). The second expression follows by integrating (u_k+v_k t)^(B−1) over t∈[0,1]. Here v_k>0. As L→∞ for fixed B, block identification succeeds with probability→1; individual identification is capped by 1/m. The B=2 case equals the pairwise Bayes calculation in Paper 01.

**Proposition B2 (asymptotic information threshold).** Fix A>1/2 and m feasible. Allow B=B_L to grow with L. Let C_A=D(Bern(A)||Bern(1/2))=ln 2 + A ln A+(1−A)ln(1−A). For limsup ln B_L/L<C_A, S_B(L)→1; for liminf ln B_L/L>C_A, S_B(L)→0. Proof for A<1: below threshold choose t∈(1/2,A) with D(t||1/2) above the limiting upper rate. LLN gives T≥Lt with probability→1; union bound and Chernoff show no false count reaches Lt with probability→1. Above threshold choose t∈(A,1) with D(t||1/2) below the limiting lower rate. LLN gives T<Lt w.h.p.; a single binomial point at ceil(Lt) has probability exp[−LD(t||1/2)+O(log L)] by Stirling. Independence gives at least one competitor reaching Lt w.h.p. For A=1 true count is L; below ln 2 the union bound suffices, above ln 2 the number of false exact matches is binomial with mean (B−1)2^(−L)→∞ and variance at most its mean, so uniform tie success tends to zero. At equality no limit is asserted. For B fixed at 1 the assertion is immediate. □

Priority: this is the iid random binary code ensemble, and the capacity threshold is classical Shannon coding, not a new information-theoretic breakthrough. See Mézard & Montanari, https://doi.org/10.1093/acprof:oso/9780198570837.003.0006 and https://arxiv.org/abs/2305.09450 (exact random ensemble error). Contribution is experimental calibration using the matched-meaning construction, not capacity itself. This result gives exact trial-count targets at arbitrary B,m and matched known-meaning accuracy; no inference to human learning without calibration.

## C. Lexical architecture: closing the arbitrary-price coexistence gap

Use all original Paper 03 assumptions: finite distinct scores, positive scene masses, independent public price law ν (may be atomless), positive adjacent D_i, 2≤m≤n−2, deterministic nonrepeated noiseless queries, first free. Let R_m, F_m(γ), Γ_m, B and δ>0 be as in Paper 03 Theorems 1–3. In particular every inventory with any nonmonotone predicate has one-read regret at least R_m+δ; truncation after first read increases decision regret by at most B H(P).

**Theorem C1 (coexistence for every price law and strict quantitative upper bound).** At γ=Γ_m there exist both an all-cut optimum and a nonmonotone optimum making paid reads on a positive-probability event, even when ν is continuous. Furthermore

0<Γ_m≤B−δ/(m−1)<B,

and every boundary-optimal policy with a nonmonotone inventory has expected paid reads H≥δ/(B−Γ_m)>0.

Proof. There are finitely many inventories I (the predicates are functions on n finite scenes, modulo complement). For each I there are finitely many nonrepeated deterministic query trees including stop and binary actions. For fixed γ a per-price minimizer exists and is measurable: each tree's conditional cost is a continuous piecewise-affine function of price, and choose a first minimizer in a fixed finite ordering. Let F_I(γ) be its integrated minimum. For any feasible policy H≤m−1, so |F_I(γ)−F_I(γ')|≤(m−1)|γ−γ'| by taking minimizers at either fee. Take γ_j↑Γ_m from below. At each γ_j all global optimal inventories are nonmonotone by Paper 03. By finiteness a single such I occurs infinitely often. Along that subsequence continuity gives F_I(Γ_m)=F_m(Γ_m)=R_m. Select a measurable minimizing policy P for I at Γ_m. An all-cut optimum also attains R_m by definition. For P, truncation and the uniform nonmonotone one-read gap give L(P)+BH≥R_m+δ. Since L(P)+Γ_m H=R_m, subtract to obtain (B−Γ_m)H≥δ. Thus Γ_m<B, H≥δ/(B−Γ_m)>0, and H≤m−1 yields the upper bound. The same truncation argument applies to every nonmonotone boundary optimum. □

This strengthens the RC95 theorem, which asserted coexistence only for finite price support and allowed Γ_m=B. It relies on the already established uniform one-read gap and finite scene inventory; it does not assert coexistence after arbitrary correlated prices, noisy repeated reads, or infinitely many scene predicates. The positivity of δ is crucial.

**Corollary C2 (frontier maximum and diagnostic).** The supremum defining Γ_m is attained even for arbitrary ν under the original assumptions: the boundary nonmonotone P has H>0 and (R_m−L(P))/H=Γ_m. The original upper bound B is never attained in this regime. At the transition the observable expected additional query count of every nonmonotone optimal policy is uniformly bounded away from zero, whereas a cut optimum has a zero-paid-read policy. This is a sharp qualitative discontinuity in the set of optimal behaviors, not a prediction that actual humans choose either optimum or that lexical meaning follows task utility. It suggests joint measurement of inventory architecture and actual query trajectories.

Priority boundary: finite policy envelopes, optimal quantization, costly decision trees and Lipschitz continuity are standard. See original Paper 03 references, in particular https://arxiv.org/abs/0805.4338 and https://www.sciencedirect.com/science/article/pii/S002001901500023X. The strengthened all-optima theorem is specific to the Paper 03 model; novelty still needs independent expert comparison.

### C3. Continuous-price example with explicit critical fee

Four equally likely scenes with scores 0,1/3,2/3,1 and independent price uniformly distributed on [0,1] satisfy all original assumptions. The optimal one-read loss is D=1/144, the area of one adjacent tent. For any injective two-bit inventory the three possible matching roots are as in Paper 03 §4.1. The root (01,23) weakly minimizes the continuation regret among all three matchings at every price: on the middle gap its regret is zero; on each outer gap only one scene is on its side of the price, and pairing it with the closest other scene minimizes the relevant tent. The paid branch probability is 1/2 for all pairings, so clipping by γ/2 preserves this order. A second distinct matching resolves each two-scene branch. Hence the optimal injective loss is twice the integral over one adjacent gap of min(tent,γ/2). The tent has height 1/24 and slope magnitude 1/4. For 0≤γ≤1/12 the integral on one gap equals γ/6−γ² (cap rectangle minus two small triangles); beyond that it is 1/144. Thus C(γ)=γ/3−2γ² up to 1/12, and C=1/72 thereafter. Noninjective optimum remains D by the original four-scene proof. The unique crossing C(Γ)=D occurs at

Γ=(1−1/√2)/12≈0.0244078.

The injective optimum at the crossing pays on a price set of total length 2(1/3−4Γ); each such branch has probability 1/2. Its expected paid lookups are H=1/3−4Γ=1/(3√2)≈0.235702, while a two-cut optimum pays zero. This supplies a closed-form atomless example and an exact diagnostic of the coexistence theorem. It does not assert that participants have these costs or behaviors.

## D. Soft posterior learning: exact matched-exposure sign reversal

Let the teacher and prior be as in A, but the learner sample full hypotheses with probability proportional to [prior(x) likelihood(y|x,S)]^β, β>0. Unlike prior-only tempering, this raises the likelihood to the same power. Set f_β,S(z)=Σ_{u∈z}r^(−β|u|), where the sum ranges over binary vectors in a coset of C_S, and |u| is Hamming weight.

**Theorem D1.** The conditional learner distribution on quotient W, given observed syndrome z, is

P_β(w'|z,S) = R^(β 1{w'=0}) f_β,S(z−φ_S(w')) / Σ_v R^(β 1{v=0}) f_β,S(z−φ_S(v)).

Proof: for a fixed quotient coset w', each projected vector in its image coset has exactly K_S lifts; all full hypotheses in the coset have the same prior weight. The powered likelihood equals a common constant times r^(−β d_H). Summing over the projected coset gives the numerator; K_S cancels. Average over the original observation-noise syndrome to obtain the chain. For β finite all entries are positive and the stationary law unique. At β=1 the posterior-sampling invariant quotient prior has mass R/(R+|W|−1) at zero, independent of schedule. As β→∞ the per-word probability concentrates uniformly on MAP maximizers (finite state space); A1 is the limit. Stationary distributions converge to A2 because the limiting chain has a unique stationary law and the simplex is compact. A schedule whose supported masks are all surjective gives the constant regular mass R^β/(R^β+|W|−1). The latter is not generally invariant under other schedules when β≠1; teacher noise is not powered. If one simultaneously changes teacher accuracy to q_β=r^β/(1+r^β), the learner is ordinary posterior sampling with tempered prior, so the common-prior stationarity returns.

**Theorem D2 (strict sign reversal with matched budget and marginals).** Take four binary coordinates and regular class C={x:x_1=x_2}. Let A choose {1,2} or {3,4} with probability half, and B choose {1,3} or {2,4} with probability half. Both always expose two coordinates and give each coordinate inclusion 1/2. For every q∈(1/2,1), R>1 and β>0 the stationary regular masses satisfy

p_A(β)>p_B(β) for 0<β<1;
p_A(β)=p_B(β) for β=1;
p_A(β)<p_B(β) for β>1.

Proof. Put a=R^β, s=(r^β+r^(−β))/2>1, ε=2q(1−q)∈(0,1/2), t=a/(a+1). Every mask in B is surjective, as is {3,4}, so learner regular probability is t independent of teacher. The informative mask {1,2} has even/odd powered likelihood coset ratio s: (1+r^(−2β))/(2r^(−β)). The regular posterior probability on observed even parity is t0=as/(as+1); on odd parity t1=a/(a+s). Conditional on a regular teacher, regular learning probability on this mask is u=(1−ε)t0+εt1; conditional on an irregular teacher, v=εt0+(1−ε)t1. Hence p_A=[(v+t)/2]/[1−(u−v)/2] and p_B=t. Subtraction gives

p_A−p_B = [1/2]/[1−(u−v)/2] × a(a−1)(s−1)[1−ε(s+1)]/[(a+1)(a+s)(as+1)].

All factors except 1−ε(s+1) are strictly positive. At β=1, ε[(r+r^(−1))/2+1]=1 by substitution r=q/(1−q). Since s is strictly increasing with β>0, the factor is positive below one and negative above one. □

This produces a directional discriminating prediction rather than merely a size difference: the same schedule contrast reverses sign between flattened and sharpened posterior sampling. It does NOT prove that human uncertainty behaves like a single β; mixtures, alternative priors, memory, strategies, or misspecified teacher channels may give other signs. β is a phenomenological parameter of this model. Classical power likelihoods, Gibbs/EM and syndrome decoding are not novel. The particular exact matched-budget reversal is a candidate original result pending priority search and external proof review. The previous MAP example is not enough to derive this reversal without specifying finite-temperature behavior.

**Theorem D3 (binary symmetric-experiment generalization).** The sign reversal does not rely on parity. Let two latent classes have prior odds R>1 and a finite observation channel with an involution exchanging the conditional laws of the two classes. Assume at least one pair of outputs has unequal positive likelihoods (a noisy informative pair). Compare a learner sampling the full powered posterior at β>0 under this channel against one under an uninformative channel, with the original teacher channel unchanged. Then its unique stationary favored-class mass is strictly above the uninformative mass for β<1, equal at β=1, and strictly below for β>1. The conclusion also applies when each latent class has the same number of equiprobable full states and the observation's class likelihood ratios are those of this powered quotient (as in D2); do not apply it to a general hidden-state marginalization after powering, which need not commute with the power.

Proof for the binary-class channel. Partition outputs into orbits of the involution. An orbit of size two with conditional probabilities (l,h) and (h,l) has orbit mass h+l under either class. Orient so h≥l. If l>0 define L=h/l≥1 and ε=1/(L+1). Conditional on this orbit, the signal is a BSC of likelihood ratio L. Let a=R^β, s=L^β, t=a/(a+1). Its favored-class learner probabilities from true favored and disfavored teachers are u_j,v_j as in D2 with this ε,s. A fixed orbit or an equal-likelihood pair is uninformative (u=v=t). A pair with l=0 reveals the class exactly (u=1,v=0). Both these cases contribute zero to v−t+t(u−v). In an imperfect informative orbit D2's algebra gives

v_j−t+t(u_j−v_j)=a(a−1)(s−1)(L−s)/[(L+1)(a+1)(a+s)(as+1)].

Thus every imperfect informative pair contributes a nonzero term with sign(1−β), and all other contributions vanish. Average over orbit masses, common to both teacher classes. Let u,v denote the averaged transition probabilities. At least one imperfect informative orbit implies both u<1 and v>0. The stationary mass is v/(1−u+v), and its difference from t has numerator v−t+t(u−v) and positive denominator 1−u+v. This proves the claimed strict sign. □

Connection to earlier work found during RC96: Kirby, Dowman & Griffiths (2007), https://doi.org/10.1073/pnas.0608222104, Methods eqs. (6)–(10), explicitly use exponentiated-posterior learners and derive the powered-prior invariant law for likelihoods that are constant-or-zero at each datum. They explicitly note that their noisy mapping model does not satisfy this condition. The standard two-language MAP overlap/noise result is also in Griffiths & Kalish (2007), §5.2/Table 1. Thus neither the interpolation between MAP and sampling nor the noiseless powered-prior invariant law is novel. D3 identifies an exact direction of deviation for noisy symmetric channels, and D2 constructs a same-budget/same-coordinate-marginal realization. These are candidate extensions of that earlier framework, not new discovery of exponentiated posterior learning. A particularly relevant external review question is whether the noisy binary sign criterion has already been published as a consequence of those earlier works or in the statistical literature.

## E. Exact acquisition-to-transmission bridge (Papers 01 and 02)

Use the matched independent-block construction of B1, uniform prior over the Bm individual hypotheses, and L independent labelled observations per generation. Each teacher draws data according to its candidate's joint law; the learner samples an individual hypothesis from the exact posterior under the same channel and prior. Denote the block posterior on data D by p_j(D). Define α=E[p_J(D)|J=1] where by symmetry this does not depend on the chosen true block (the notation means p_1 conditional on J=1). Let S be the Bayes block-classification success of B1.

**Theorem E1.** For B≥2,

α=E_D Σ_j p_j(D)^2,   S²≤α≤S,
λ=(Bα−1)/(B−1),
Pr(J_t=J_0|J_0)=1/B+(1−1/B)λ^t.

For every t≥1 the exact original individual-hypothesis recovery probability is the last expression divided by m. For B=1 block recovery is trivially one and individual recovery 1/m after one generation.

Proof. Under the uniform block prior, symmetry identifies each conditional mean E[p_j|J=j] with α. The tower property gives E[p_J(D)]=E_DΣ_j p_j(D)^2. The pointwise inequalities (max p)^2≤Σ p²≤max p and Jensen give the bounds. All diagonal entries of the induced B-state block kernel equal α and every off-diagonal entry equals (1−α)/(B−1) by permutation symmetry; thus K=λI+(1−λ)U with U the uniform-resampling kernel. Since U²=U, K^t=λ^t I+(1−λ^t)U. Posterior mass is uniform within every block because the hypotheses' data laws and prior weights coincide. This proves the individual formula. Jensen also gives α≥1/B, so λ∈[0,1]. □

For 1/2<A<1, with r=A/(1−A), B1's independent binomial counts yield the explicit exact formula

α=E[r^T/(r^T+Σ_{j=2}^B r^{U_j})], T~Bin(L,A), U_j iid Bin(L,1/2).

For A=1 use uniform posterior on all exact matches. Evaluate via multinomial histograms of the U_j or direct sums for small B. Below the random coding threshold in B2, α→1 and λ→1; above it α→0 and λ→0. This links precise information-theoretic acquisition bounds to posterior-sampling transmission using the same teacher/channel/prior, rather than asserting an analogy. It does not derive the task-energy model of Paper 03 or identify actual human priors. Both the posterior collision identity and symmetric stochastic matrix algebra are standard; the narrow application is to the matched-experiment construction. No independent novelty claim for these general facts.
