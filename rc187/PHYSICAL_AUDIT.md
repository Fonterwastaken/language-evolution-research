# RC187 — independent physical polynomial audit and review boundary

## Direct probability derivation

Let d be the fixed restrictor size, n=2^d, rho=1-2p, X uniform over bit vectors and Z obtained by independent flips. For any vector z with j ones, the posterior on X has probability
  P(X=x | Z=z) = (1+rho)^(d-H(x,z)) (1-rho)^H(x,z) / n.
This follows directly from symmetry, uniform input and Bayes' formula. For a count predicate with truth values q_k, all z of equal weight yield the same posterior. Define
  A_j(rho) = sum_x q_|x| (1+rho)^(d-H(x,z)) (1-rho)^H(x,z),
  M = sum_k binom(d,k) q_k.
The actual Brier gain for observation of the noisy count is then
  J(rho)= [sum_j binom(d,j) (A_j(rho)-M)^2]/n^3.
The numerator is an integer polynomial of degree at most 2d. Independently define h_k=2q_k-1 and
  B_l = sum_k h_k sum_s (-1)^s binom(l,s)binom(d-l,k-s).
The Fourier expression is J(rho)= [sum_{l>=1} binom(d,l) B_l^2 rho^(2l)]/(4 n^2).

The replay builds both polynomials independently, using direct enumeration of true bit vectors and Hamming distances on one side and combinatorial Fourier coefficients on the other. It asserts 4 times each physical numerator coefficient equals n times the corresponding spectral numerator coefficient. Thus agreement is an identity of polynomials, not a grid test, for every enumerated rule. Exact BigInt arithmetic, 1016 rules, 15352 equalities for d=2..8. No tolerance and no floating point. Reproduce with node rc187/check_physical_polynomial.js; results.json contains endpoint classifications. The general Fourier equality is classical, and RC185 proves reduction from all detailed predicates to count predicates for positive rho; these finite checks do not replace that analytical argument.

## Endpoints and tie cases

At rho=0 observation is independent of the scene, so every detailed Boolean rule has zero gain. At rho=1, J=Var(E[Q|C(X)]). Strict convexity of the centered norm in each individual count coordinate (positive count probability and at least two counts) gives the same deterministic reduction as RC185, including the noiseless endpoint. The largest possible gain is 1/4: parity is balanced for every d>=1 under fair statuses. All maximizers at rho=1 are exactly count predicates with binomial-weighted prevalence 1/2, not necessarily thresholds. For d=2 these are masks 2,5; for d=3 masks 3,5,10,12; for d=4 masks 10,21. All d=4 interior ties are as in RC186; the extra D class is a convex combination (M+3P)/4 and co-maximizes only at the second crossing. No claim is made for arbitrary-dimensional intermediate noise.

## Review checklist (not reviewer approval)

1. Verify RC185 reduction: posterior depends on the conditional scene mean for each true count; K invertible for rho>0; each fractional coordinate makes the independent rounding Jensen comparison strict. This assumption permits independent unobserved outsider bits but not arbitrary leakage.
2. Verify the three/four-student polynomial envelope and all equality cases. The new Lean module has 13 candidates, not a compiler certificate yet. In particular four_upper and four_attained concern the reduced polynomial; they do not themselves certify its general physical derivation. Direct polynomial audit above is a distinct check.
3. Verify RC181 count-path theorem separately: different count prior and transition kernel. It cannot be cited as if it applied to the binomial channel. The counterexamples RC182/183/185 forbid such an extrapolation.
4. Distinguish the Brier score from Shannon mutual information. The former is a centered noise-stability objective; neither Courtade-Kumar nor Majority Is Stablest is being solved by this result. The latter theorem is asymptotic/low-influence, and the known stronger symmetric Fourier conjectures have counterexamples (Mossel, O'Donnell, Oleszkiewicz, Annals of Mathematics 171, 2010, https://annals.math.princeton.edu/2010/171-1/p05). Classical noise-stability identities are prior art. A proof-level novelty decision on the particular finite count envelope remains open.
5. The single-predicate optimizer is not a full lexicon; the actual human observation channel, prevalence, communicative selection and lexical diversity are distinct empirical assumptions. No proof of semantic universals in natural languages follows from these examples.

## Release status

RC185 at commit e0a080716ee831e0446f86a9e8aab910270cc4f9c40e8af42af8483d156ce5df passed all five workflows, including aggregate 449+8 axiom audit (run 49923807311) and exact replay (49923807275). RC186 has 13 added theorem declarations, making 462 the expanded candidate target, not a verified count. RC187 does not modify Lean declarations, hypotheses or audit policy. New independent human experiments, specialist review and proof-level priority determination have not been performed. Existing results may be shared for criticism. A breakthrough announcement remains blocked; no preprint submission or outreach occurred in this checkpoint.


RC188 repairs all compiler-reported defects from RC186; see [repair ledger](../rc188/COMPILER_REPAIR.md). Full certification pending.
