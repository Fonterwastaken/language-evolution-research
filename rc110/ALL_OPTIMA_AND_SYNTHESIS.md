# RC110B: all-optima classification, exact excess, and the identification/transmission bridge

These analytical results supplement MATHEMATICAL_SUBMISSION.md. They do not claim independent priority.

## 1. All optimal inventories near the discontinuity

Use the four-scene family of the main RC110 note, with the strict conditions 0<d<1/6 and w3*d<min(w1,w2)/6. Canonical mask representations are 2,4,6,8,10,12,14 (complements identified). For EVERY budget 0<=B<B*, the complete set of optimal inventories is {{6,12},{10,12}}. At B=B*, the complete set is {{2,14},{12,14}}.

Proof: Below B*, no noninjective inventory is feasible. A two-bit injective inventory must use two of {6,10,12}. Equality with the affine lower bound requires equality in each per-price bound, since all price weights are positive. At the second price any positive regret gives a strict inequality V_t+(2/d)R_t>2q: the action-only bound with constant 12 is already valid, and 2/d>12. Thus each supported deterministic tree must decide t2 perfectly and have V_t=2q. If 12 is absent, either root (6 or 10) separates scenes 2 and 3. Since a perfect t2 decision also separates scene 3 from 0,1, it isolates scene 3 in its own transcript cell. The contrast is 2q, forcing total TV>=4q, contradiction. Thus 12 is required. Both {6,12} and {10,12} realize the same endpoints used in the main proof: query 12 then the other predicate in branch 01 at t1; query 12 alone at t2; query 12 then the other predicate in branch 23 at t3, or stop after 12 for the cost endpoint. Mix the t3 endpoints. This proves necessity and sufficiency at every budget in the lower segment.

At B*, an injective inventory cannot attain the lower value, since its bound gives 2q(w1+w2+w3), larger by 2qw1. The strict assumption implies that any collision spanning t1 or t2 costs strictly more than B*. Therefore the sole possible nonsingleton signature class is {2,3}, and the other two classes are {0},{1}. At t3, every policy incurs regret >=qd, so feasibility at B* forces zero regret at t1,t2 and minimal regret qd at t3. Since d<1/6, the unique Bayes-optimal action on {2,3} is positive. Both t2 and t3 have TV>=2q (their action TV), and equality globally forces V_t1=0. In a perfect t1 tree, scene 0 is separated from 1,2,3. Zero TV is possible only if 1,2,3 share one cell: class 1 has contrast -q and class {2,3} has +q. The root must therefore be cut 14. The other bit, while preserving the collision 2,3 and distinguishing 0 and 1, is either 2 or 12. Both inventories attain B* and the stated V; {2,14} uses the main witness, {12,14} queries 14 at t1 and 12 at t2,t3. Mixtures cannot evade the conditions since all per-tree excesses are nonnegative. QED.

Boundary cases (d=1/6 or equality of the price-mass condition) can admit additional ties and are not covered by this all-optima statement. The value theorem still holds on the closed-inequality parameter range.

Independent exact verification: node rc110/verify_architectures.js enumerates every canonical inventory, exact per-price partition scores, minima and affine lower bounds at each strict parameter configuration. Results are saved in architecture_results.json. It checks the complete sets of candidate optimal inventories at zero, along the affine lower segment (by affine support and explicit endpoints from the main note), and at entry.

## 2. Exact worst-case balanced semantic excess for a deterministic perfect trace

Fix any deterministic task a and perfect deterministic transcript f, so f refines a. In each action class A, let M_A=p(A) and let m_C be the masses of its transcript cells. For stochastic meanings b,d with prevalence 1/2, the exact supremum over all pairs of the extra TV is

    sup [V(f)-V(a)] = sum_A 2 max_{J subset of cells in A} min(sum_{C in J} m_C, M_A-sum_{C in J} m_C).

Proof: write z_C=sum_C p_x(b_x-d_x), so |z_C|<=m_C. Within an action class, the excess is sum_C |z_C|-|sum_C z_C|=2 min(P,N), where P is the sum of positive z_C and N is the absolute sum of negative z_C. Taking J to be the positive cells bounds this by 2 min(sum_J m_C,M_A-sum_J m_C). For attainment choose a maximizing J independently per class. Assign nonnegative cell contrasts in J with total c=min(mass(J),mass(A\J)), respecting each cell mass, and nonpositive contrasts outside J with total -c, respecting their capacities. Such assignments exist by the defining minimum. Put h(x)=z_C/m_C on each cell, b=(1+h)/2,d=(1-h)/2. Every class has zero aggregate contrast, hence each meaning has prevalence 1/2, the action TV is zero, and equality holds simultaneously in all classes. QED.

This is an exact deterministic-transcript quantitative statement, not a minimax formula for randomized policies: a single contrast must serve all sampled trees. In particular with uniform scenes a nontrivial split forces excess at least 2/n. It gives a stronger diagnostic than counting cells alone and exposes the subset-sum dependence for unequal masses.

## 3. A precise common mathematical bridge for Papers 01–03

Let X have a finite prior p with positive masses, Z be generated by a fixed observation channel, and K be the posterior-resampling transition X→Z→X' where X' is conditionally independent of X given Z and follows its true posterior. For two (possibly stochastic) meaning labels b,d, write h=b-d, m(Z)=E[h(X)|Z]. The total variation V of the two joint labelled experiments is E|m(Z)|. The Bayes binary identification error with equal meaning priors is e=(1-V)/2. The posterior-return quadratic energy is Q=<h,Kh>_p=E[m(Z)^2], by conditional independence. Since |h|<=1, Jensen and |m|^2<=|m| give the sharp universal inequalities

    V^2 <= Q <= V,  or equivalently  (1-2e)^2 <= Q <= 1-2e.

The lower equality requires |m| constant almost surely; the upper equality requires |m| in {0,1} almost surely. Both are attainable by a binary symmetric channel and a reveal-or-erase channel, respectively, with a fair binary scene and opposing labels. If A is a deterministic function of Z (e.g. the correct action at zero regret), the energy difference is exactly

    Q_Z-Q_A = E[(E[h|Z]-E[h|A])^2].

This follows by expanding the square and using the tower identity. TV may have equality even when this energy difference is positive. If h has zero action-conditional mean, as in the balanced witnesses above, Q_A=V_A=0, and the forced extra information quantitatively implies forced posterior energy at least V_Z^2. In particular at the fixed pair of RC109, the general acquisition-to-transmission inequality applies only when the same prior, channel and label contrast are used. It is not a proof of linguistic change or a new general data-augmentation identity. The contribution is the precise conditional connection between the storage obstruction and the two statistical measurements.

## 4. Submission checklist

The independent mathematical manuscript can be circulated for expert review as a candidate contribution: the precise model, analytic proof, counterexamples and exact code are available. The formalized original finite frontier is being checked separately by Lean CI; the parametric family and all-optima statement are not yet fully mechanized. External novelty review is still required. Paper 01's general multiway Chernoff theorem and Paper 02's arbitrary-rank syndrome decomposition have analytic arguments in RC109, but their full Lean implementations and sharp unrestricted schedule optimization are outside this submission. No human experimental claim is being submitted. No manuscript has been sent to an editor or external reviewer by this checkpoint.
