# Why the cost of a second question changes the best dictionary

**Konrad Spyrka — short mathematical note for review, 17 December 2026.** Developed with substantial AI assistance. Conditional mathematical results, not independently reviewed.

## The question

An agent must decide whether to act in a hidden scene. It can store a small fixed dictionary of yes/no questions and ask one for free, but extra questions cost money. Should the dictionary contain simple threshold questions or a code capable of separating every scene?

## 1. Four scenes, two questions

The hidden score e is 0, 1/3, 2/3 or 1, each equally likely. The publicly known price t is 1/6, 1/2 or 5/6, each equally likely and independent of e. Acting pays e-t; abstaining pays zero. Before seeing price or scene, choose at most two Boolean questions about the scene. The first lookup is free, the second costs gamma. Minimize expected loss relative to perfect scene information, including fees.

| Scene | Score | Threshold A: e>=2/3 | Threshold B: e=1 | Alternating C |
|---|---:|:---:|:---:|:---:|
| 0 | 0 | no | no | no |
| 1 | 1/3 | no | no | yes |
| 2 | 2/3 | yes | no | no |
| 3 | 1 | yes | yes | yes |

Dictionary A,B cannot distinguish scenes 0 and 1. A,C separates all four.

**Theorem.** The optimal loss is F(gamma)=min(gamma/3,1/72), with transition at gamma=1/24.

**Attainment.** With A,B, use A for price 1/2 and B for price 5/6. At price 1/6 use A: the two low scenes are indistinguishable and their mean payoff is zero. The unavoidable loss is (1/4)(1/6) conditional on that price, hence 1/72 overall. With A,C, read A at every price. At the two outer prices only one of its two equally likely answer branches needs a second question to resolve the correct action. At the middle price A suffices. Thus gross regret is zero and expected fee is (2/3)(1/2)gamma=gamma/3.

**Lower bound.** Every non-injective dictionary merges two scenes. Pick an intervening price from the three midpoints. The two scores lie on opposite sides, at distance at least 1/6 each; even after reading the whole dictionary the regret conditional on that price is at least 1/24, giving overall loss at least 1/72. An injective two-bit dictionary on four scenes necessarily uses both binary bits with two yes and two no scenes apiece. At either outer price the correct action singles out one scene. After the first lookup the branch containing that scene also contains one other scene. Stopping incurs at least 1/24 regret conditional on the price; resolving the branch incurs gamma/2 expected fee conditional on the price. Thus every injective dictionary costs at least (2/3)min(1/24,gamma/2). The bound remains true under mixtures of policies. Combining the two cases proves the formula. QED.

## 2. General resource phase

For n ordered distinct scores e0<...<e(n-1) with positive scene masses, independent public price law giving positive mass to each open adjacent score gap, and dictionary size 2<=m<=n-2, there is a positive critical fee Gamma no larger than (max e-min e)/4. Below it every optimal dictionary includes a non-threshold predicate and uses extra lookups with positive probability. Above it every optimal dictionary consists of exactly m threshold cuts and uses no extra lookup. At equality both types of optimum exist.

**Proof in five steps.**

1. A dictionary of score cuts partitions the scores into ordered intervals. Their conditional means increase. For a fixed price the best action using the full signature is constant or switches at a boundary already stored in the dictionary. One free read suffices.
2. In a one-read policy, orient each used predicate toward the higher-mean answer group. On the price set where it is used, replacing it by a cut at the mean price maximizes the integrated payoff, by independence. Any inversion (a lower score selected while a higher score is not) makes this improvement strict because the two distinct scores cannot both be correctly selected at that price. Hence some optimal one-read dictionary uses only cuts. Every optimum must contain exactly m cuts: otherwise a missing cut between adjacent indistinguishable scores can replace an unused predicate and strictly improve on the positive-price-mass gap. The previous policy remains available outside that gap.
3. At zero fee, start with the best m-cut dictionary. It has m+1 intervals, fewer than n. Split one nonsingleton interval at an adjacent gap. The two new means straddle every interior price between those adjacent scores, so the extra cell strictly improves expected payoff. The resulting m+2 cells fit in m bits since 2^m>=m+2. Thus free composition strictly improves on every one-read policy.
4. Conditional on a first answer, the maximum value of perfect scene information at a price t is the Jensen gap E[(e-t)_+]-(E[e]-t)_+. For scores in [a,b], the secant bound on the convex positive-part function bounds this gap by (t-a)(b-t)/(b-a)<=(b-a)/4 when a<=t<=b (zero outside). To see the first bound, the secant gives E[(e-t)_+]<=(b-t)(E[e]-a)/(b-a); subtract (E[e]-t)_+ and maximize in the mean, attained at mean t. A paid continuation cannot improve the best one-read policy once its fee is at least (b-a)/4.
5. Write R_m for optimal one-read regret, L(P) for a policy's regret excluding fees and H(P) for its expected number of extra lookups. Its loss is L(P)+gamma H(P). Thus Gamma=sup over H(P)>0 of (R_m-L(P))/H(P), positive by step 3 and bounded by step 4. For gamma below Gamma some policy beats R_m, so steps 1–2 exclude threshold-only dictionaries and one-read optima. Above Gamma all policies with positive H cost strictly more than R_m, and step 2 gives the architecture. At Gamma the one-read optimum ties. To obtain the other optimum for arbitrary price laws, note that for each fixed inventory only finitely many nonredundant deterministic trees are needed at each price. The minimizing tree can be selected measurably by first minimum of finitely many continuous functions of price, and each inventory's optimal value is Lipschitz in the fee with constant m-1. Take a sequence of fees increasing to Gamma from below; finiteness of inventories gives a fixed nonmonotone optimal inventory along a subsequence. By continuity its value at Gamma is R_m. Its one-read value strictly exceeds R_m by step 2, so an optimal policy there must use extra lookups. QED.

## 3. A different theorem: a jump in information at a fixed regret budget

This is **not the fee model**. Keep the four scores and three prices above, but scene masses are now (1,1,1,2)/5. There are two equally frequent binary meanings: positive on scene 3 versus positive on scenes 1 and 2. Their positive-label mass difference by scene is (0,-1,-1,2)/5. Allow arbitrary reads within a single fixed inventory of at most two predicates, with Bayes-optimal actions and gross regret R, no query fee. The complete observation trace includes the public price, actual queried masks and answers.

For each price and terminal cell C, the Bayes action incurs the smaller of the summed positive and negative payoff margins. The trace's labelled information difference contributes the absolute value of the summed label mass differences in C. Let V denote this sum averaged over public prices (the weighted labelled TV in the manuscript, not normalized conditional TV between positive labels). Then the exact minimum V subject to R<=B is

    8/15 - 12 B             for 0 <= B < 1/90
    max(0, 2/5 - 12 B)      for B >= 1/90.

The jump at B=1/90 has size 2/15.

**A complete finite check, with integer arithmetic.** Encode a subset of scenes by the mask sum of 2^i over scene indices. Identify complements and drop constants, so the available masks are 2,4,6,8,10,12,14. There are 1+7+21=29 inventories. Generate every legal terminal partition of a cell C by either stopping, or reading an available mask and recursively partitioning both nonempty branches with the remaining masks. This covers all nonredundant decision trees; repeated reads and constant answers cannot split a cell. For each of the three prices independently, compute the two scores of every partition, then add all triples. In integer units x=90 R, y=15 V, use p=(1,1,1,2), h=(0,-1,-1,2), scaled scores (0,2,4,6), price numerators (1,3,5); on a cell use min(sum p_i max(e_i-t,0),sum p_i max(t-e_i,0)) and |sum h_i|. Every mixture **within one inventory** yields the convex hull of these points. Even for a hidden independent seed the full trace determines a compatibility cell, and trace likelihood is a common nonnegative multiplier of its indicator; homogeneity of min and absolute value gives affinity of both scores. This need not hold for coarsened traces. Do not mix across inventories.

Here is the complete table of nondominated lower convex hull vertices, grouping inventories with the same hull. A budget permits moving horizontally to the right of a vertex; a line joins consecutive vertices within each row only.

| Masks stored (comma-separated within an inventory; semicolon between inventories) | Vertices (x,y) |
|---|---|
| empty; 4; 6 | (7,0) |
| 2; 2,4; 2,6 | (6,2) → (7,0) |
| 8; 2,8 | (2,8) → (4,4) → (7,0) |
| 10 | (5,2) → (7,0) |
| 12 | (2,4) → (3,2) → (7,0) |
| 14; 4,14; 10,14 | (3,0) |
| 2,10; 8,10 | (2,8) → (5,2) → (7,0) |
| 2,12; 4,12; 8,12 | (1,6) → (3,2) → (7,0) |
| 2,14; 6,14; 8,14; 12,14 | (1,4) → (3,0) |
| 4,6 | (6,4) → (7,0) |
| 4,8 | (1,8) → (3,4) → (7,0) |
| 4,10 | (3,4) → (4,2) → (7,0) |
| 6,8 | (1,12) → (2,8) → (4,4) → (7,0) |
| 6,10 | (0,10) → (4,2) → (7,0) |
| 6,12; 10,12 | (0,8) → (3,2) → (7,0) |

For x<1 only inventories beginning at x=0 are feasible. Their lower envelope is y=8-2x, attained by the segment from (0,8) to (3,2) (masks 6,12 or 10,12). Every vertex in those inventories lies above that line. For x>=1 all vertices of all inventories obey y>=max(0,6-2x) (including the vertices at x=0), and the segment (1,4) to (3,0) attains it; beyond 3 the zero endpoint remains feasible. Convexity within each inventory preserves the bounds. The table therefore proves the stated frontier. Reproduce all 2745 partition triples with [check_frontier.js](check_frontier.js). This is a finite exhaustive derivation, with the wider parametric result proved separately in the full manuscript and supported by its actual-unit Lean theorem. If the inventory is independently redrawn each trial, the lower convex hull across all inventories joins (0,8),(1,4),(3,0), eliminating the jump. The fixed commitment is essential.

## Review and limits

Is this reusable-inventory constraint already treated in constrained feature acquisition or disclosure theory? Can the architecture phase or the exact jump be recovered from a known theorem? The model deliberately has ordered scores and threshold decisions, so it does not explain why natural-language quantifiers are monotone. The separate noisy-observation model has counterexamples even without threshold payoff. See [full manuscript](../PAPER_03_REVIEW_RC118.md), [random-inventory relaxation](../rc169/RANDOM_INVENTORY_BOUNDARY.md), [formal certificate](../rc193/FINAL_CERTIFICATE.md), and [binomial counterexample](../rc185/BINOMIAL_CHANNEL.md). No human confirmation or independent novelty determination.
