# Sharp matched-exposure bounds with unequal marginals and a fixed budget

This closes the closed-form unequal-frequency case left to linear programming in Paper 02 §2. It is an analytical result using elementary fixed-cardinality polytope geometry; novelty has not been independently established.

## Theorem

Let O be a random b-subset of {1,...,n}, with prescribed inclusion probabilities p_i∈[0,1] and Σp_i=b (integer). Fix a nonempty target subset S of size s≤b. Write T=S^c, m=n−s, k=b−s. Let A_h be the sum of the h smallest p_i for i∈T, and B_h the sum of the h smallest (1−p_i) for i∈T. Empty families of constraints are ignored. Then the exact range of d=P(S⊆O) is [L,U], with

    L=max(0,Σ_{i∈S}p_i−s+1),
    U=min{ min_{i∈S}p_i,
           min_{h>m−k, h≤m} A_h/(h−m+k),
           min_{h>k, h≤m} B_h/(h−k) }.

For s>b the range is {0}; for S=∅ it is {1}. Both endpoints and all intermediate values are realized by actual distributions on b-subsets. Sorting two lists outside S suffices to evaluate the upper bound.

## Proof

The event S⊆O has probability d. Split the inclusion mass of each coordinate into its contributions x_i=P(i∈O,S⊆O) and p_i−x_i. On the first event x_i=d for i∈S and Σ_{i∈T}x_i=kd. Both conditional vectors must lie in the unit cube after dividing by their event probabilities. Thus for each j∈T,

    max(0,p_j−1+d) ≤ x_j ≤ min(p_j,d),

and d≤p_i for i∈S. On the complementary event at most s−1 coordinates of S occur. Therefore Σ_{i∈S}p_i−sd ≤ (s−1)(1−d), or d≥Σ_{i∈S}p_i−s+1. The outside intervals admit masses with sum kd exactly when

    Σ_{j∈T}max(0,p_j−1+d) ≤ kd ≤ Σ_{j∈T}min(p_j,d).

These inequalities are equivalent to the two subset families Σ_{j∈V}(1−p_j)≥(|V|−k)d and Σ_{j∈V}p_j≥(|V|−m+k)d for all V⊆T (expand the sum of maxima/minima over choices of each term). Nonpositive right-hand coefficients are automatic; for fixed size h the strongest inequality comes from the smallest h values. This yields exactly U.

For sufficiency choose x_j in those intervals with the correct sum (fill residual greedily from the lower endpoints). Conditional on S⊆O, the vector x/d has entries 1 on S, lies in the cube, and has integer total b. Conditional on the complementary event, (p−x)/(1−d) lies in the cube with total b and its S-sum at most s−1. Omit a conditional vector whose event has zero probability. We need each vector to be the expectation of a distribution over permitted integral subsets. For the polytope {v∈[0,1]^n:Σv=b,Σ_{i∈S}v_i≤s−1}, any fractional point has at least two fractional entries (integer total). If two fractional coordinates are within the same part S or T, perturb one up and the other down in both directions. If at most one fractional entry lies in each part, there are exactly two fractional entries and the S-sum is noninteger, so its integer upper bound is slack; perturb across the two parts in both directions. Hence a fractional point cannot be a vertex. The bounded polytope is the convex hull of its integral vertices. The same argument without the cap yields the fixed-budget cube slice, and coordinates fixed to one stay fixed. Thus both conditional distributions exist and mixing them with weights d,1−d realizes the specified marginals and d. The unrestricted fixed-budget cube slice shows nonempty feasibility for every admissible p, so L≤U. □

## Consequence for the original transmission theorem

In the independent fair-feature posterior-sampling model of Paper 02, with fixed observation accuracy q and a=(2q−1)^2, every Walsh eigenvalue is a^|S| d_S. Given arbitrary matched singleton marginals and fixed budget, the exact worst t-step L² operator diameter is

    max_{S:|S|≥2} a^(t|S|) (U_S^t−L_S^t).

Proof: same constant and singleton modes, common diagonal basis, and the just-proved attainable extremal probabilities for each S. Choose the S maximizing the discrepancy and realize the endpoint schedules. With no fixed budget, the classical Fréchet bounds L=max(0,Σ_S p_i−s+1), U=min_{i∈S}p_i are attainable: upper by nested intervals, lower by arranging complements consecutively around the unit circle with lengths 1−p_i (their union has length min(1,Σ_S(1−p_i))); coordinates outside S can be independent. No equality claim about row-TV or arbitrary dependent feature priors follows from this spectral result. The equal-marginal fixed-budget formula of Paper 02 is recovered, tested in 56 parameter settings.

`unequal_schedule.py` independently constructs actual rational schedules by recursive rounding, tests 560 nonuniform marginal fixtures and 754 endpoint/interior schedules (some intervals degenerate), and verifies every marginal, budget and target containment probability exactly. It does not merely optimize a numerical objective. Analytical proof and exact tests only; this unequal-marginal result is not yet a Lean theorem.

Priority: the fixed-cardinality polytope and its one partition cap are standard hypersimplex/partition matroid ideas; the novelty candidate is the explicit interval plugged into the matched-exposure transient operator diameter. Compare standard combinatorial probability bounds, dependent rounding and matroid base polytopes before claiming a new mathematical priority result.
