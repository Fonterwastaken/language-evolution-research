# RC119: complete parametric fixed-dictionary frontier

This closes the missing upper-budget portion of RC110 analytically. It uses the same fixed-inventory, complete observable transcript model, independent prices, arbitrary Boolean queries, at most two stored predicates, no query fee, gross decision regret budget B. All randomization is independent of the hidden scene except through observed answers. RC110's hidden-seed reduction applies. Nothing here assumes human learners follow the model.

## Theorem

Scores (0,1/3,2/3,1), masses (1-4q,q,q,2q), 0<q<=1/5, meaning contrasts (0,-q,-q,2q) after weighting. Prices (1/6,1/2,2/3+d), 0<d<=1/6, positive weights w1,w2,w3 summing to one, with w3*d<=min(w1,w2)/6.

Define c=min(1/3+2d,2/3-2d), g=c-d, B0=q*w3*d, B1=B0+q*w2/6, B2=B1+q*w3*g. Then g>=1/6, and the complete minimum TV frontier is

    F(B) = 2q(w1+w2+2w3)-2B/d,           0<=B<B0
         = 2q(w2+w3)-12(B-B0),          B0<=B<=B1
         = 2q*w3-2(B-B1)/g,             B1<=B<=B2
         = 0,                           B>=B2.

The overlapping endpoints agree. There is a jump of size 2q*w1 at B0, and a change of slope at B1 whenever g>1/6. The RC109 original case q=1/5,d=1/6,wj=1/3 has g=1/6, so the two upper linear segments merge and recover exactly max(0,2/5-12B). This is a complete closed-form budget frontier on the RC110 family, not a classification of arbitrary scene laws.

## Proof

The lower segment and the entry point B0 follow from the RC110 proof, which uses noninjective inventory infeasibility below B0 and the injective affine supporting inequality. Its witnesses use inventory {6,12}. For completeness, the injective lower bound is V+(2/d)R>=2q(w1+w2+2w3), and any noninjective dictionary incurs R>=B0. The zero-cost and B0-cost witnesses in {6,12} have V=2q(w1+w2+2w3) and V=2q(w1+w2+w3). Their mixtures attain the low segment.

For every deterministic transcript partition, V_t is one of 0,2q,4q. Indeed the only positive contrast is 2q on scene 3 and the only negative contrasts are -q on scenes 1 and 2. Thus the absolute sum is 4q, 2q or 0 according as the cell containing scene 3 contains zero, one or two of the negative scenes. Scene 0 has zero contrast.

At t2=1/2, V_t=0 implies one cell contains 1,2,3. Its negative payoff margin is at least q/6 and its positive margin is 7q/6. Hence gross Bayes regret is at least q/6. At V_t=2q or 4q we use only nonnegativity of regret. At t3=2/3+d, V_t=0 again puts 1,2,3 together, so R_t>=q*c (their negative total is q*(1/3+2d), positive total q*(2/3-2d)). At V_t=2q, the positive scene shares a cell with at least one negative scene, so both margins are at least q*d, and R_t>=qd. At V_t=4q we use R_t>=0. Additional scenes in a cell cannot decrease its minimum of nonnegative margins.

Since d<=1/6 and g=c-d=min(1/3+d,2/3-3d)>=1/6, every one of these three possibilities satisfies the two per-price affine inequalities below. At t1 use V_t,R_t>=0.

    t2: V_t+12 R_t>=2q;       V_t+(2/g) R_t>=q/(3g)
    t3: V_t+12 R_t>=2q+12qd; V_t+(2/g) R_t>=2qc/g.

For the t3, V=4q case in the second inequality, c<=2g follows from d<=g. The other cases are direct substitutions. Multiply by price probabilities and sum. Hidden-seed equivalence and linearity extend both inequalities to arbitrary randomized policies on a fixed inventory. For R<=B these give

    V>=2q(w2+w3)-12(B-B0)
    V>=2q*w3-2(B-B1)/g

and V>=0. The first is the middle segment lower bound and the second the last segment lower bound. No claim is made that these three bounds alone give the low segment, which requires the inventory-entry obstruction.

For exact attainment at all upper budgets, use the *same* inventory {2,14} throughout, whose predicates are {1} and {1,2,3} in zero-indexed scenes. Let A=0/123 and C=0/1/23 denote legal partitions; use the Bayes action on every cell. The three per-price triples
    (A,C,C), (A,A,C), (A,A,A)
have respectively (R,V)=(B0,2q(w2+w3)), (B1,2q*w3), (B2,0). At t1 A has zero regret and contrast; at t2 C has zero regret and TV 2q, A has regret q/6 and zero TV; at t3 C has regret qd and TV 2q, A has regret qc and zero TV. These statements follow by direct margin sums; e.g. for C at t3 the positive margin on 23 is q(2/3-2d)>=qd. Mix consecutive triples using an independent coin whose identity need not be visible. The attained (R,V) interpolates linearly, by RC110's hidden-seed equality. At B>=B2 retain the last policy. Thus all lower bounds are attained and the theorem follows.

## Exact independent finite verification

Run node rc119/verify_full_frontier.js. The program generates legal leaf partitions recursively for every canonical inventory of size at most two, evaluates integer-scaled actual margins, verifies both new global per-price supporting inequalities, and checks all three upper-budget witnesses. It deliberately does not rely on the symbolic proof or the older RC110 verifier. The finite grid is a regression test, not the proof for real parameters. The analytical theorem includes non-grid points and all budgets, by the inequalities above.

## Scope of formal verification

The exact normalized continuum theorem `RC122.exact_full_frontier` and the raw-inventory theorem `RC145.exact_raw_frontier` both compiled and passed their individual module axiom audits at commit 9e8b6f7bc04a1de49e18ac5b75461e564ee28df40c5cb529df4c1e3a0407c881 (run 49769492213, job 153325593011). The proof files are unchanged at RC152. This establishes the real-parameter optimum for finite mixtures of nonredundant depth-two trees with one common inventory, not merely a grid regression. The physical units factor q, arbitrary terminating history-to-tree reduction and passage from general independent seed laws still have analytic proof bridges; the whole-project release audit remains open. See [RC152 compiler evidence](../rc152/COMPILER_CLOSURE.md). No worldwide priority clearance or human validation. The exact four-scene fixed-resource result is the narrow contribution for mathematical review.
