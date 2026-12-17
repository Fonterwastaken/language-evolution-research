# RC190 — Acquisition without revealing candidate meanings: full hypothesis audit

This addresses Sonia Ramotowska's extrapolation suggestion and the remaining gap between binary hypothesis discrimination and acquiring an unfamiliar word. It is an exact ideal-observer extension, not a human result. No Lean change, no independent review or novelty determination.

Let X be uniform over counts 1,2,3,4 in a fixed restrictor of five circles. f=at most two (mask 3), g=between two and three inclusive (mask 6). Truth tables use bit k-1 for count k. For any of the 16 functions Q on these four supported counts, training data are iid (Z,Q(X)). Cue Z consists of two bits. Matrices with rows X=1,2,3,4 and columns Z=00,01,10,11, divided by 16:

same-block K0:
4 4 4 4
0 0 8 8
4 4 4 4
8 8 0 0

separated K1:
3 1 9 3
1 3 3 9
3 9 1 3
9 3 3 1

Same-block uses fair-tie majority of f and g followed by independent padding; separated uses independent 25% flips of f,g. Both have uniform cues and known-rule Bayes accuracy 3/4 for f and g, with full individual prediction experiments equivalent up to cue permutation. This equality is NOT asserted for every one of the 16 candidates.

## Theorem: full hypothesis identifiability and noncomparability
For a truth vector q in {0,1}^4, the four probabilities P(Z=z,Y=1) are (q^T K)/4. Cue marginals are fixed, so equality of those four entries is equivalent to equality of labelled laws. K0 has rank two: rows 1 and 3 equal the average of rows 2 and 4, and rows 2 and 4 are independent. Two rules have the same law iff q1+q3+2q4 and q1+q3+2q2 match. This gives exactly 11 equivalence classes on the 16 rules, namely [[0],[1,4],[2],[3,6],[5,10],[7],[8],[9,12],[11,14],[13],[15]]. The separated channel K1 is a row permutation of the Kronecker square of the binary symmetric channel [[3,1],[1,3]]/4, with determinant of the binary factor 1/2, hence invertible. Every one of the 16 count rules is identifiable in that arm. Its exact minimum pairwise TV is 32/128. This is a result on the full finite candidate class, not merely the original pair.

The scene channels are Blackwell incomparable: if K1=K0G for a stochastic garbling G, equal rows 1 and 3 of K0 force equal rows of K1, contradiction. If K0=K1G, every entry of K1 is positive; each column of K0 having both zero and positive entries is impossible, since one zero output implies the corresponding entire column of G is zero. Therefore there is no general claim that one channel improves every decision problem or every semantic task.

For ANY learner, with any prior, randomization, or response procedure independent of the hidden target, training distributions of f and g under K0 coincide. On conflict counts 1 and 3, averaging equally over independently randomized targets f and g gives exactly 1/2 accuracy, regardless of sample size, because the two true responses are complementary and the learner's response distribution is identical. This holds with common target-independent cue training; it fails if the experiment leaks target-specific metadata or the final probes identify the target. For a fixed target, performance may differ from 1/2 due to bias; do not claim a per-target bound. Under K1 the laws are distinct; for full-support finite priors, posterior consistency follows from the law of large numbers for log-likelihood ratios (all positive where the true law has support, with impossible candidates eliminated when a zero-likelihood event occurs). Thus ideal full-class acquisition converges to the true rule on the supported counts. No implication about unsupported counts or new restrictor sizes: any two extended truth tables agreeing on the training support induce identical training data, so an arbitrary-prior guarantee for such extrapolation is impossible.

## Exact finite predictions
The replay groups sequences by vectors of product likelihoods, retaining their exact multiplicities. For each data sequence with likelihoods l_i, the uniform-prior Bayes predictor on count k selects the larger of sum_{i:q_i(k)=1}l_i and sum_{i:q_i(k)=0}l_i, with fair tie breaking. Sum correct predictions weighted by the true-target likelihood. All calculations are BigInt until reporting decimal proportions. We check all 120 hypothesis pairs per channel, all probability masses, pair TV and matched known-rule accuracy. Eight-example mean conflict accuracy (equal targets):
| Uniform prior | Same-block | Separated |
|---|---:|---:|
| Two nominated rules | 0.5000 | 0.8495 |
| All six balanced rules | 0.5000 | 0.8312 |
| All sixteen rules | 0.5000 | 0.7893 |
The primary prediction is the direction and the same-block information obstruction, not exact human accuracy. Broadening the hypothesis class lowers the separated-arm finite prediction. There is no assumption participants know this finite class or use its prior. Reproduce: node rc190/check_acquisition.js. The generated JSON contains exact conditional prediction numerators and denominators.

## Essential design corrections
1. Freeze a first experiment on one restrictor size (five circles), with novel layouts/identities on fully visible test scenes. Conflict counts 1 and 3 are primary. Count 0/5 and new restrictor sizes are distinct extrapolation tests, not consequences of the four-count theorem. The artificial determiner must be the same across training and test; avoid a payoff or a change in response instruction that can itself signal the rule.
2. Randomize target f/g independently of cue condition and cue-order/symbol assignment. Cue calibration is identical across targets within channel; do not name target meanings or show a candidate list. Verify equality of generated training likelihoods including metadata, trial durations, stopping and instructions. Do not balance labelled samples after generation unless rederiving the joint likelihood. Test comprehension in a separate sample; estimate the confusion matrix and known-rule response profile, not only mean accuracy. A common response bias cannot distinguish identical target laws, but target leakage can.
3. Three conceptual levels: (A) channel intervention and acquisition of assigned meaning; (B) free choice/lexical selection under information reward (RC181, RC185); (C) long-term population transmission (Paper 02). A positive A does not identify B or C. Ask Sonia to prioritize A and advise on an extrapolation paradigm. For B independently manipulate informativeness incentive and noise; C requires separate transmission chains. No empirical conclusion about origins from A alone.
4. Existing Cognition study (Ramotowska, van Maanen, Szymanik 2026, DOI 10.1016/j.cognition.2026.106523) found advantages for several universal properties in novel quantifier learning; this is prior evidence for learnability, not a randomized comparison of these matched channels. Public data listed at OSF gv25w. Prior repo RC112 model competition on count-defined conditions found the per-count beta baseline lower held-out log loss than structured model (185 cleaned participants, .52615 vs .56010; 196 sensitivity, .54028 vs .58482). The structured-minus-flat bootstrap intervals include zero overall. This is prior stored analysis, not a fresh raw-data reproduction or evidence for this channel. The paper's full text and OSF were not accessible through the current web retrieval; ask the authors for design feedback, not assume unreported details. Do not use the historical analysis as confirmatory evidence.
5. For a controlled adult pilot, obtain institutional supervision/ethics and consent; preregister participant-level mean conflict difference, stratified randomization, calibration equivalence margin justified before main study, missing-outcome bounds, separate pilot and confirmatory samples, and power from pilot variance and an independently defined meaningful effect. Preserve alternative rules and report false positives. A positive main effect without successful calibration demonstrates an intervention effect but not matched human informativeness. A null result with successful calibration and adequate precision challenges the behavioral prediction. No data collection here.

## Publication boundary
A conditional mathematical candidate contribution can be reviewed now. Full mechanization of this new identifiability extension not performed; the frozen 462+8 certificate covers its earlier listed declarations only. General semantic universals, actual perceptual channels, lexical selection and historical emergence remain open. No claims of peer review, priority, or breakthrough.

RC191: [candidate formalization](../rc191/FORMAL_SCOPE.md) of full-mask quotient, minimum TV, incomparability and equal-law consequences. Await aggregate compiler result.
