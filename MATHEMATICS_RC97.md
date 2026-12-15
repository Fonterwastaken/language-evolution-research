# RC97: three extensions and a negative result

15 December 2026. AI-assisted working proofs, not independent review. The previous checkpoint is preserved. Numbering below is new and does not replace the RC96 statements.

## P1-97: general matched-channel pair discrimination

Let the known-meaning experiments be Blackwell equivalent to a BSC of accuracy A=(1+θ)/2, with 0<θ≤1, as in Paper 01. The common cue marginal is μ. Write σ_i(z)=E[X_i|Z=z]/θ∈{−1,1} almost surely (Paper 01 Theorem 2). For candidate pair i,j define d_ij=μ{σ_i≠σ_j}. The cue law is independent of the true candidate, and conditional on z, the label equals σ_i(z) with probability A under candidate i. Thus the exact equal-prior binary Bayes error after L independent labelled trials is

E_L(d)= Σ_{k=0}^L binom(L,k)d^k(1−d)^(L−k) e_k(A),

e_k(A)= (1/2) Σ_{h=0}^k binom(k,h) min(A^h(1−A)^(k−h),(1−A)^h A^(k−h)).

Proof: conditioned on the cue sequence, labels at agreement positions have identical likelihood under both hypotheses and cancel; at disagreement positions, multiplying each label by σ_i gives k independent Bernoulli(A) vs Bernoulli(1−A) observations. The cue sequence has the same distribution in both models, and k is binomial(L,d). Average the conditional equal-prior error. This requires neither independent labels nor independent posterior signs across hypotheses. RC96's independent-block model has d=1/2 across blocks. For d=0 the laws coincide. The error is nonincreasing in d by coupling the Bernoulli indicators of informative trials and noting e_{k+1}≤e_k (ignore an observation). It is strictly decreasing for L≥1 and 0<A−1/2, by the positive-probability event of crossing k=0 to k≥1 for d in the interior (endpoints follow by the same comparison or the explicit formula). The bound

(1/2)(1−d)^L ≤ E_L(d) ≤ (1/2)[1−d+d sqrt(1−θ²)]^L

follows by retaining k=0 and by the geometric-mean likelihood bound; when θ=1 both bounds coincide. Here 0^0=1 in the finite probability expressions.

For B distinct identifiable blocks with uniform block prior, minimum cross-block distance d_min>0, the randomized maximum-likelihood block error satisfies

P(error) ≤ min(1,(B−1)[1−d_min+d_min sqrt(1−θ²)]^L).

Indeed, for each true block i and wrong block j, the probability of likelihood_j≥likelihood_i under i is at most the single-trial Hellinger affinity raised to L (sum sqrt(p_i p_j) over all observations); take the union bound. The affinity is exactly 1−d_ij+d_ij sqrt(1−θ²), by conditioning on the common cue. A sufficient design target is L≥ln((B−1)/ε)/[−ln(1−d_min+d_min sqrt(1−θ²))] when the bracket lies in (0,1). If it is zero, one trial distinguishes every pair. No exact multiway law follows from pair distances alone. This is a new extension within the project, using standard testing tools; no priority claim for Hellinger/union bounds.

## P2-97A: nonlinear regular classes and general observation channels

Let H be finite, ∅≠C⊊H, with prior weights R>1 on C and 1 outside C. For a finite common observation alphabet Y, let ℓ(y|h)>0 for every h,y. A state-independent mask can be incorporated in y, retaining only supported masks. Write M_C(y)=max_{h∈C}ℓ(y|h), M_I(y)=max_{h∉C}ℓ(y|h), and Λ=max_y M_I(y)/M_C(y). The teacher uses the stated full-support channel, the learner uses this MAP rule with uniform ties. The following holds without any linear or group structure:

(1) The chain has a unique stationary law and its C-mass is one iff R>Λ.
(2) If τ_y denotes the uniform-tie probability of output in C and η=min_{h∈C} Σ_y ℓ(y|h)(1−τ_y), its stationary C-mass p satisfies p≤1/(1+η). In particular R≤Λ implies η>0 and p<1. The bound is not generally sharp.

Proof: define A_y as the set of MAP maximizers for y. Every teacher can produce every y, so the learner outputs precisely the nonempty set U=∪_y A_y, and each h∈U has strictly positive transition probability from every teacher. The chain restricted to U is positive, irreducible, and aperiodic; all other states are transient. Every state of U has positive stationary mass. Hence C-mass is one iff U⊆C, iff R M_C(y)>M_I(y) for every y (at equality at least one irregular maximizer is selected with positive probability). This is exactly R>Λ. Stationary flow from C to I is at least p η; reverse flow is at most 1−p. Balance proves (2). Full support and tie policy are essential.

For independent bit flips and any nonempty proper subset C⊂{0,1}^n, a supported mask S with observation z has M_C proportional to r^(−d_H(z,projection_S C)). If z∉projection_S C, an irregular exact completion exists, so M_I/M_C=r^d. If z∈projection_S C the ratio is ≤1. For R>1, the condition is therefore R>r^D, with D the largest covering radius over supported masks (if D=0 the condition is automatic). This generalizes A3's threshold, not A1's linear quotient or A4's monotonicity. Irregular states need not be exchangeable, and monotonicity of stationary mass for nonlinear C is not asserted.

## P2-97B: generalized two-class drift and failure without symmetry

For two classes let a>1 be the learner's effective prior odds, t=a/(a+1). On a symmetric paired output orbit the teacher's likelihood ratio is L>1, but the learner uses a possibly mismatched effective likelihood ratio s>1 (including an aggregated powered likelihood). The conditional favored posterior is as in RC96 D2. Let u,v be favored-class output probabilities from favored and disfavored teachers, respectively, and define drift D=v−t+t(u−v). Direct simplification gives

D= a(a−1)(s−1)(L−s)/[(L+1)(a+1)(a+s)(as+1)].

The stationary probability minus t is D/(1−u+v). Orbit masses common to both teacher classes yield a weighted sum of these drifts. Thus the sign criterion is about effective likelihood distortion, not temperature by itself. If all informative imperfect orbits have 1<s<L (respectively s>L), with at least one positive-mass such orbit, stationary mass is strictly above (respectively below) t; uninformative or perfectly revealing orbits with matching learner contribute zero. This supplies a common statement for D2 (s=(r^β+r^(−β))/2) and D3 (s=L^β); these two powers must not be conflated. Proof of the identity is elementary substitution; exact computational tests and candidate Lean proof accompany it.

**Counterexample to removing symmetry.** Teacher output probabilities for output 0 are 1/16 under favored and 7/16 under disfavored; output 1 probabilities are 15/16 and 9/16. Set original odds R=2, β=2, so t=4/5. Power the binary posterior (no hidden states). The learner probabilities for favored are 4/53 and 100/109; u=(1/16)(4/53)+(15/16)(100/109), v=(7/16)(4/53)+(9/16)(100/109). The stationary mass is 3172/3953>4/5. This reverses the symmetric-channel sharpened prediction. Therefore even a calibrated β does not determine the sign unless the relevant symmetry or distortion condition is verified. For general channel, D gives the exact sign but no universal β ordering. The counterexample does not contradict RC96 D3.

## P3-97: optimal design bound for the four-scene phase

Assume four equally probable scenes, strictly increasing scores e_0<e_1<e_2<e_3 in [0,1], m=2, independent price law, each adjacent tent has positive integral D_i. Define outer tent peaks h_0=(e_1−e_0)/8, h_2=(e_3−e_2)/8, and central h_1=(e_2−e_1)/8. Then over all admissible price laws

max_ν Γ_2(ν) = 2h_0 h_2/(h_0+h_2).

In particular at equally spaced scores the maximum is 1/24, attained by equal mass at the three gap midpoints; no continuous price law can exceed it. This improves the generic bound B for this particular geometry and gives a design objective, not a power optimum for people.

Proof. In Paper 03's injective model the matching (01,23) is pointwise optimal: in the central gap both branches have zero regret; in an outer gap the single extreme scene lying on one side of price is best paired with the closest other scene on the other side. Equal scene weights give the same branch probability 1/2. Clipping by γ/2 preserves the order; outside the score range all regret is zero. Any second matching distinguishes the two scenes of a branch. Thus C(γ)=∫[min(r_01,γ/2)+min(r_23,γ/2)]dν, while noninjective optimum is D=min(D_0,D_1,D_2), as proved in Paper 03. Put g=2h_0h_2/(h_0+h_2). Since g/2<h_i for i=0,2 and 0≤r_i≤h_i, min(r_i,g/2)≥r_i g/(2h_i). Hence C(g)≥g/2(D_0/h_0+D_2/h_2)≥D, proving Γ≤g via the phase theorem. For attainment put mass w_i=k/h_i at each gap midpoint, where k=(Σ_{i=0}^2 1/h_i)^−1. All D_i=k>0. For γ≤g, outer tents are clipped, so C(γ)=γ/2(w_0+w_2), strictly increasing, and C(g)=k. Thus Γ=g. The midpoint solution and continuity of the clipped integrals also show this bound is a supremum over atomless laws by smoothing each atom in its gap and using strict crossing. No claim is made for unequal scene weights or more than four scenes.

## P3-97 corollary: threshold versus design contrast

Write d_i=e_{i+1}-e_i and span T=d_0+d_1+d_2. The preceding theorem gives max_ν Γ_2 = d_0 d_2/[4(d_0+d_2)] ≤ (T-d_1)/16, with equality exactly for equal outer gaps. Consequently the supremum over strictly ordered score geometries with T≤1 is 1/16, not attained because d_1>0. The attaining midpoint construction has D_min=(8 Σ_i 1/d_i)^−1, which vanishes as d_1→0. Thus increasing the critical fee alone can destroy the absolute utility contrast; equal spacing at fixed span instead maximizes D_min by Cauchy–Schwarz. This is a trade-off between mathematical design objectives, not a human power calculation.

## Integration boundary

P1-97 identifies actual observation disagreement, P2-97B establishes why class-level temperature cannot be inferred without symmetry, and P3-97 provides a utility-optimal manipulation. A shared formal framework would still need a mechanism connecting a chosen inventory to the actual cue kernel, learning priors, and behavioral costs. These extensions do not supply that link and should not be marketed as an established unified origin-of-language theory.
