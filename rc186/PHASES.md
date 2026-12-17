# RC186 — exact count-noise classification for three and four students

The previous RC185 gave a sufficient high-noise condition, the exact two-student phase and a low-noise obstruction for every even size. Here we close the entire interval for d=3,4, without extrapolating it to arbitrary dimension. The objective remains the one-predicate Brier gain for a count-only noisy observation, with independent fair statuses and independent symmetric flips. All detailed Boolean functions are allowed, and RC185 proves reduction to count functions for 0<t=rho^2<1.

For a count truth table with values a,b,... in {0,1}, the Krawtchouk coefficients in RC185 give reduced score R_d=4^(d+1) J/t. The full classification can be verified by the explicit coefficient table below, or the exact replay. The formula for d=2,3 is also connected to the direct posterior-variance formulas (no spectral premise) in the new Lean module. The new module is a candidate until aggregate compiler/axiom evidence is available.

## d=3
All possible reduced scores:
0; 12+12t+4t²; 12+12t+36t²; 48+16t²; 64t²; 48t.
For 0<t<1 the fourth strictly exceeds all others, using t<1, t²<1, and t²>=0. Only masks 3 and 12 attain it (truth tables 1100 and 0011 in count order). Thus J=(48t+16t³)/256 exactly; every optimizer is majority or its complement, all noise levels in the open interval.

## d=4
The ten reduced scores from all 32 masks:
0 [0,31]; 16+24t+16t²+4t³ [1,15,16,30]; 64+64t²+64t³ [2,8,23,29]; T=144+24t+16t²+36t³ [3,7,24,28]; 96t+144t³ [4,27]; D=16+24t+16t²+196t³ [5,11,20,26]; M=64+96t+64t²+16t³ [6,12,19,25]; 16+24t+144t²+36t³ [9,13,18,22]; P=256t³ [10,21]; 96t+16t³ [14,17].

T strictly dominates scores 0,1,2,7,9 in this zero-based list by t,t²,t³<1 and nonnegativity. M strictly dominates score 4: difference=64(1-t)(1+t+2t²)>0. D=(M+3P)/4, so D never strictly wins but ties when M=P. Consequently J=t*max(T,M,P)/1024.

Let alpha be the unique root in (0,1) of 20-18t-12t²+5t³, and beta the unique root in (0,1) of 4+6t+4t²-15t³. T-M is four times the first polynomial. Its derivative -18-24t+15t² is negative because t²<=t. Signs at 0 and 1 are opposite. For the second, divide by t³: 4/t³+6/t²+4/t-15 strictly decreases from +infinity to -1. Thus B-C (M-P) has unique root beta. Direct rational signs bracket alpha between 4/5 and 17/20 and beta between 19/20 and 49/50, giving alpha<beta. Exact optima:
* 0<t<alpha: T masks only (centered thresholds).
* t=alpha: T and M masks.
* alpha<t<beta: M masks only (central adjacent count pairs 1,2 or 2,3, with complements).
* t=beta: M, P AND D masks (additional truth patterns, not just the two curves).
* beta<t<1: P masks (parity/complement).
At t=0 all predicates give zero gain; at t=1 the channel is noiseless and the classification must be recomputed by variance alone. The result is a finite conditional theorem, not a discovery of a natural-language universal.

## Formal status
The new module Formal/RC186CountPhases.lean contains 13 candidate declarations: direct posterior bridges for two/three students, exact polynomial classes, comparison and attainment of the four-student envelope, a high-noise spectral comparison and the no-go two-block bound. It does NOT mechanize all of RC179–185, the general count reduction, or the root-order proof. The previous 449+8 certificate is preserved at its exact commit. No new proof escapes, no change to audit policy. New certificate requires the compiler and axiom log.

## Priority boundary
The elementary Fourier formula and majority's first-level extremality are established. See O'Donnell, Analysis of Boolean Functions, Section 2.5/5.3 (https://www.cs.cmu.edu/~odonnell/analysis-of-boolean-functions/), and Mossel, O'Donnell, Oleszkiewicz, Noise stability of functions with low influences: Invariance and optimality, Annals of Mathematics 171 (2010), DOI 10.4007/annals.2010.171.295 (their counterexamples to stronger symmetric-majority conjectures make general extrapolation especially unsafe). This finite count-only phase result is not the same as the asymptotic Majority Is Stablest theorem, and not a solution of a known general noise-stability conjecture. The narrow mathematical result is ready for proof criticism only. Empirical selection pressure and observation model still require independent tests.


[RC187 independent physical derivation and endpoint classification](../rc187/PHYSICAL_AUDIT.md) checks the direct posterior and Fourier polynomials coefficient-by-coefficient. At rho=0 all predicates tie; at rho=1 precisely the count-only predicates of binomial prevalence 1/2 maximize. Formal scope unchanged.

RC189 update: all 13 RC186 declarations are certified in the aggregate 462+8 audit; see [certificate and precise scope](../rc189/FINAL_CERTIFICATE.md). The analytical equality cases and general reduction remain distinct from that certificate.
