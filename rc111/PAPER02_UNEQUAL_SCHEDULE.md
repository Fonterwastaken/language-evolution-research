# RC111 — Paper 02: sharp arbitrary-marginal fixed-budget schedule spectrum

Let 0<b<n, |O|=b almost surely, and p_i=Pr(i in O), so 0<=p_i<=1 and sum_i p_i=b. For a nonempty target subset S of size s<=b let r=n-s, k=b-s, and list outside marginals u_1<=...<=u_r. The possible containment probability q=Pr(S subset O) is exactly the interval [L,U], where

L=max(0,sum_{i in S} p_i-s+1),

U=min( min_{i in S}p_i, min_{j=k+1,...,r} (j-sum_{l=r-j+1}^r u_l)/(j-k), min_{j=r-k+1,...,r} (sum_{l=1}^j u_l)/(k-r+j) ).

Empty minima are omitted. For s>b the containment probability is zero. For S empty it is one. The degenerate budgets b=0,n are deterministic.

Proof. Partition schedule laws according to the event E={S subset O}. For q in (0,1), let z_j be unconditional inclusion probabilities of outside coordinate j on E. Then sum z_j=kq and max(0,u_j+q-1)<=z_j<=min(q,u_j). On E the inside coordinates have inclusion q, and outside conditional marginals z_j/q belong to the k-hypersimplex. Off E the conditional inside marginals are (p_i-q)/(1-q), and outside marginals (u_j-z_j)/(1-q). They belong to the b-hypersimplex intersected with sum over S <= s-1 exactly when q>=L and q<=min_S p_i, assuming the displayed outside box-and-sum constraints. Both polytopes are convex hulls of the relevant indicator vectors: if an extreme point has two fractional coordinates within one group, perturb them in opposite directions; otherwise there are at most two fractional coordinates, one in each group. Their sum must be integral; if the S bound is tight its integral right side excludes any fractional inside coordinate, and if slack a perturbation across the two groups is possible. Hence no fractional extreme point. The ordinary hypersimplex follows by the same two-coordinate perturbation. Therefore conditional marginals suffice to construct actual schedule distributions. The boundary q=0 or q=1 follows directly by those polytopes or by compactness.

The outside box-and-sum feasibility condition is
sum_j max(0,u_j+q-1)<=kq<=sum_j min(q,u_j).
For the first inequality expand the max over subsets; only subset size j>k produces a nontrivial upper bound, and the worst subset consists of the j largest u's. For the second expand the min over subsets where u is selected; only j>r-k gives an upper bound and the worst subset is the j smallest. This gives U. All possible q satisfy L<=q<=U, and the polytope argument gives sufficiency. Since p is in the hypersimplex, some law exists and the interval is nonempty. QED.

Under Paper 02's uniform independent binary prior, known masks and independent bit noise with a=(2 accuracy-1)^2, the Walsh eigenvalue on S is a^s q. For independently sampled rounds j with possibly different marginal vectors, budgets and noise, compute L_{j,S},U_{j,S} separately. The sharp matched-marginal operator diameter is
max_{|S|>=2} (product_j a_j^|S|) (product_j U_{j,S}-product_j L_{j,S}).
Take the maximizing S and choose endpoint-attaining laws at each round. The constant and singleton modes match; no temporal adaptive dependence is assumed. The result covers arbitrary unequal marginals and fixed observation count without the per-S LP of the previous draft. For all equal p_i the formula reduces to the earlier symmetric endpoint formula.

Independent check: 852 seeded fixtures, 1704 SciPy HiGHS optimizations over actual schedule weights, n=2..7, including degenerate marginal vectors; max absolute numerical discrepancy 3.3306690738754696e-16. Formula evaluated with exact rational arithmetic; LP cross-check floating point. The proof is analytical, not yet mechanized. General correlated linear-observation noise uses the RC109 syndrome formula; the product-mask theorem here does not extend to arbitrary correlated noise without further constraints.

Prior work: Rafferty, Griffiths & Klein (2014), DOI 10.1111/cogs.12112, already analyze convergence under parameter dropping, including nonuniform dropping in section 5.1.4 and Appendix A.4. Our comparison fixes individual marginals and varies their joint law; it targets transient operator differences, not a new convergence theory. Griffiths & Kalish (2007) establish posterior-sampling invariant-prior dynamics. Rafferty, Griffiths & Ettlinger (2013), DOI to be checked before use, warn that learnability alone does not establish a cultural universal. No claim of independent first priority.
