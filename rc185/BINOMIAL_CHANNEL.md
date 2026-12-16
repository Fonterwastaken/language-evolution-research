# RC185 — count-only individual noise: a general high-noise theorem and low-noise obstruction

This is a distinct channel from the uniform-count reflecting path in RC181. The two results are compatible and must not be conflated. All claims concern the single-predicate Brier information criterion, not a population lexicon or unrestricted linguistic acquisition.

Let X consist of d>=2 independent fair binary statuses of members of a fixed restrictor, and Z their independent bit-flipped versions (flip p in (0,1/2), rho=1-2p). The observer sees only C(Z)=number of positive observed statuses. Let a candidate Boolean Q be any function on X, or on X plus independent outside information not observed by this channel. Put J=Var(E[Q|C(Z)]), the reduction in Brier loss relative to the constant predictor. Write t=rho^2.

## Theorem A: restriction to count functions is a result, not a restriction on candidates

Let f(k)=E[Q|C(X)=k]. The conditional channel for counts has binomial weights pi_k=binom(d,k)/2^d and reversible operator K. It is the restriction of the usual bit noise operator to permutation-symmetric functions (identifying a vector indexed by counts with its symmetric lift). Its eigenvalues rho^j, 0<=j<=d, are positive, since the noise operator is diagonal in Walsh characters and preserves the symmetric subspace. Thus K is invertible. For independent auxiliary R_k~Bernoulli(f(k)), let P denote centering by pi. Then E R=f and
E ||PK R||_pi^2 - ||PK f||_pi^2 = E ||PK(R-f)||_pi^2 >=0.
If any f(k) is strictly between 0 and 1, two possible R vectors differing only at that coordinate have positive probability, and their centered K images differ (K preserves constants and is invertible). Thus the inequality is strict. Every optimizer is a deterministic count predicate almost surely; full support gives pointwise equality on the finite scene space. This handles arbitrarily many outside bits if they are not observed and the hypothesis has full support. It does NOT handle outside leakage at positive eta.

## Theorem B: finite explicit high-noise sufficient regime

For a deterministic count predicate put h=2Q-1. Let W_j be its squared Walsh weight at level j. Parseval gives sum W_j=1, and 4J=sum_{j>=1} t^j W_j. Let S=sum of signed statuses (choice of polarity is irrelevant), A=sum_{k=0}^d binom(d,k)|d-2k| and m=min_{k:d-2k!=0} binom(d,k)|d-2k|. Set
U=A^2/(d*4^d), L=(A-2m)^2/(d*4^d).
Since h is permutation-symmetric, W_1=(E hS)^2/d. Orient h so E hS>=0. Its maximum U is attained iff h agrees with sign(S) on all nonzero S, with arbitrary value on the single tie count for even d. Those candidates are precisely the centered thresholds and complements. Any other count rule disagrees with sign(S) on at least one nonzero count class, so E hS <= (A-2m)/2^d. A>=2m by the paired nonzero levels; hence W_1<=L<U. For such a rule, 4J<=t L+t^2(1-L). Each centered threshold satisfies 4J>=t U. Therefore if
0<t<(U-L)/(1-L),
every optimum is a centered threshold, and by count reflection and label complementation each centered threshold has the same J and is optimal. No assumed balanced prevalence, threshold utility or monotonicity prior. This is a sufficient bound, not asserted to be sharp. The first-level extremization is classical; the derived explicit finite gap and the count-observability interpretation are the narrow contribution for review.

## Theorem C: even restrictor size, low noise gives nonmonotonicity

For even d let a=binom(d,d/2)/2^d. Every monotone count rule has |E h|>=a (the nearest threshold prevalences to 1/2 are (1+-a)/2), so J<=Var(Q)<=(1-a^2)/4. The parity rule is balanced, with only degree d, hence J=t^d/4. Whenever t^d>1-a^2, parity strictly beats EVERY monotone rule; thus no optimizer is monotone. This is a positive-width low-noise regime for each even d. It is a counterexample to extrapolating RC181 to the binomial count channel. It makes the mechanism empirically testable rather than a universal proof.

For d=2 the result is exact at all 0<t<1. The eight count rules consist of constants, the four one-sided thresholds, and parity/complement. The threshold score is t/8+t^2/16, parity score t^2/4, constant zero. All optima are thresholds for t<2/3, both classes at t=2/3, parity/complement for t>2/3. In p units the critical flip is (1-sqrt(2/3))/2 (~9.18%). For arbitrary odd d at intermediate noise, the exact all-optima theorem remains open here; the sufficient high-noise condition must not be promoted to such a theorem.

## Exact independent replay

The coefficient for a fixed subset of size j is 2^-d sum_k h(k) sum_l (-1)^l binom(j,l)binom(d-j,k-l). Multiply its square by binom(d,j). The replay independently enumerates every count truth table for d=2..12, checks Parseval and the first-level gap, and compares scores by BigInt at an interior high-noise fixture, an interior counterexample fixture for every even size, and both sides and equality of d=2. 27320 score evaluations. The entire two-student phase and sufficient bound are proved above, not inferred from the grid. General intermediate noise, Shannon score in the binomial channel, multiple lexical predicates and richer perceptual models are not solved. No new Lean certification or external endorsement.

