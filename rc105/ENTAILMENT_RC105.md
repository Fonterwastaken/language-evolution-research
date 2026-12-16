# RC105 — nested meanings with matched known-label experiments: same immediate MAP, different learning curves

This adversarial extension tests all 14 nonconstant Boolean truth functions (not only the six balanced ones) in the normalized four-scene low-fee model. The same eight optimal inventory/partition cases yield 728 policy/meaning-pair rows for 91 unordered pairs. Grouping by both exact known-label posterior distributions gives 431 groups and 480 matched policy pairs. Maximal observed/exhaustive gaps remain 1/12 for each metric; unlike the balanced case, 32 pairs have equal one-trial MAP and unequal posterior recovery. No strict rank reversal occurred. `entailment.py` is an exact exhaustive check; the analytic bound in RESEARCH_RC105.md is only asserted for balanced labels. These numbers include repeated partition triples from different inventories and are not counts of independent observations.

## A. A particularly relevant counterexample for semantic entailment

Let b=1 only on scene 0 (mask 1) and d=1 on scenes 0 and 1 (mask 3). They are nested, b≤d, with base rates 1/4 and 1/2. For all 0<γ<1/24 take low-fee optimal policies

| Price | P (inventory 6,12) | Q (inventory 10,12) |
|---|---|---|
| 1/6 | 0 / 12 / 3 | 0 / 1 / 23 |
| 1/2 | 01 / 23 | 01 / 23 |
| 5/6 | 01 / 2 / 3 | 02 / 1 / 3 |

Both have zero gross regret, the same scene MAP/return 2/3 and expected paid reads 1/3. Here the inventories differ; a same-inventory assertion is not made. In units 1/12 the mass of known-label posterior values (0,1/2,1) is (7,4,1) for b and (5,2,5) for d in both arms. Consequently the individual prediction experiments are Blackwell equivalent across arms, including the unequal prior of b, by the posterior-category sufficiency theorem. The unknown-meaning prior is fair.

The counts of nonzero likelihood pairs (divided by 12) are:

| Pair | P multiplicity | Q multiplicity |
|---|---:|---:|
| (1,1) | 4 | 4 |
| (1,2) | 2 | 1 |
| (2,1) | 1 | 0 |
| (2,2) | 1 | 2 |
| (1,0) | 2 | 3 |
| (0,1) | 1 | 2 |

Both have one-trial MAP 5/8 (as guaranteed for nested truth labels). Posterior return is 7/12 under P and 11/18 under Q, gap 1/36. Their nonconstant posterior-sampling eigenvalues are 1/6 and 2/9. After two trials the optimal error is 85/288 versus 9/32, gap 1/72. Under Q the exact all-n error is (3/4)^n/2; P has strictly larger error for every n≥2 by the following criterion. Thus even *equal one-trial unknown-meaning accuracy*, in addition to matched known-label Blackwell experiments and task utility, does not imply equal learning trajectories or posterior transmission. The example uses entailment and does not rely on treating nested meanings as independent fair labels.

## B. A sharp equality criterion for arbitrary finite binary experiments

Let L,R be probability masses on a common finite alphabet. Put o=Σ min(L,R), the one-trial likelihood overlap. For n independent trials with a fair hypothesis prior, the error is E_n=(1/2) Σ_{z_1,...,z_n} min(∏ L(z_i),∏ R(z_i)). Then

    E_n ≥ o^n/2.

For every n≥2 equality holds iff on the common support {z:L(z)R(z)>0}, all L(z)≤R(z) or all L(z)≥R(z) (vacuously true if common support empty). Proof: min of the two products dominates product of the minima termwise. If any factor has a zero likelihood, both expressions are zero. Otherwise all minima are positive. If all common-support comparisons have the same direction, one of the products equals the product of minima. If there are two common-support points with opposite strict comparisons, choose a length-n sequence containing both and repeat either for the remaining positions. Both products are strictly larger than the product of minima on this sequence, making the total strict. This also proves strictness simultaneously for all n≥2. The criterion is an elementary sharpening of the standard product-overlap/TV coupling inequality; do not claim new general hypothesis-testing priority.

For nested deterministic truth labels b≤d, the overlap of any common scene channel is 1−μ{b≠d}, by RC103. Thus the channel attains the full-scene all-n error exactly iff its positive common likelihoods are ordered consistently as above. Under Q all shared pairs have first coordinate ≤ second (same orientation), so the lower bound is attained for every n. Under P both (1,2) and (2,1) appear, giving strict inequality for every n≥2. This directly answers the earlier ambiguity over whether nesting implies channel-invariant learning: it implies only one-trial MAP invariance.

## C. Reviewer relevance and limits

A linguistic illustration would be a nested pair such as “exactly two” versus “at least two,” with the actual base rates and truth tables calibrated separately. The mask example above has a particular ordering of four scenes; it does not assert those natural-language expressions have these exact truth functions or equal cognitive difficulty. The two-arm experiment tests a contrast between learning curves and one-shot accuracy. Both policies use different inventories, so the matched-inventory witness of RC102 remains separate and valuable. This new example is exact math and simulation, not participant data. No external review or global priority established.
