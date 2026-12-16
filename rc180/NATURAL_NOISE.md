# RC180 — deriving count confusion from individual-object errors

A uniform count-path channel is a designed manipulation, not an empirically established natural process. This extension replaces it by two independently specified exchangeable observation mechanisms on three students, each with a fair binary pass status. The true count X has binomial mass (1,3,3,1)/8. All count-based rules with actual truth prevalence 1/2 are the four masks 3,12,5,10 (two monotone, two alternating). No extra monotonicity prior or task payoff. This is a different balanced rule class from the six-rule uniform-count control.

1. Independently flip each student's observed status with probability 1/4. The joint probability of bit vectors x,y is 3^(3-Hamming(x,y))/512. Summing by true and perceived counts gives the joint numerator matrix
       27  27   9   1
       27  99  57   9
        9  57  99  27
        1   9  27  27
   divided by 512.
2. With probability 1/2 leave all three statuses correct, otherwise choose one student uniformly and flip that status. The joint count numerator matrix is
        3   3   0   0
        3   9   6   0
        0   6   9   3
        0   0   3   3
   divided by 48.

Both are symmetric, with binomial marginals; no ordering of utility or target-label preference is specified. The counterfactual channel conjugates each matrix by the permutation exchanging 1 and 2, which leaves binomial marginals and each count's correct-observation probability unchanged. It exchanges monotone and alternating rule classes. The shuffled channels are experimental controls, not proposed natural errors.

Exactly enumerate all 8^4 possible four-example data sequences. For each of the four candidate truth rules take product likelihoods; assign each maximizing hypothesis equal probability at a tie. Sum likelihoods over data, giving an integer transition matrix with common denominator 12*D^4. Complement symmetry permits exact two-class aggregation; let a be the probability of moving from monotone to alternating, b the reverse. Both positive, hence the unique class stationary monotone mass is b/(a+b). Exact calculations:

| Mechanism | Ordinary monotone mass | Shuffled monotone mass |
|---|---:|---:|
| Independent bit flips | 4341200/7067903 (~61.42%) | 2726703/7067903 (~38.58%) |
| Single selected bit flip | 701/813 (~86.22%) | 112/813 (~13.78%) |

Known-rule Bayes accuracy for monotone vs alternating is 45/64 vs 9/16 under independent flips and 3/4 vs 1/2 for the one-flip model. Both reverse under shuffled confusion. The latter is not a statement about unknown-rule acquisition; the transition matrix is computed separately. Reproduce with node rc180/check_natural_noise.js; compare to results.json.

This strengthens the naturalness argument only at the level of model construction: the confusion kernel can follow from an independently specified exchangeable individual-level noise process. It does NOT prove that actual people confuse counts according to either kernel, have this prior, use MAP, or favor the balanced nondegenerate hypothesis class. Posterior sampling still preserves the matched prior; the unrestricted-class collapse in RC179 remains. Empirical learning, semantic universals across variable restrictors, priority and independent review remain open. No new Lean declaration.

