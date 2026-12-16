# RC122 analysis lock candidate — primary quantifier experiment

No participant data. The accompanying script is an offline analysis prototype checked on synthetic fixtures only. Do not recruit before institutional approval/exemption, consent, data management and review of the participant interface. A separate pilot is needed to choose the meaningful effect and estimate variability. This is not a registered protocol.

## Estimand and randomization

Randomize channel within the four target-rule × cue-order strata with balanced allocation. In the actual implementation use independent server-side randomization, concealed assignments, and a pseudonymous participant identifier. The equal-weight stratum difference in mean fraction of correct conflict responses (16 per participant) is the primary estimand; all four strata receive weight 1/4. The unit is a randomized participant, not a trial. Target and order are assigned independently of the noise draws. Do not enforce an exact training truth balance by rejecting sessions; such filtering would change the iid experiment.

The input for analysis is a JSON array with one record per allocated participant: id, arm, target, order, observed, correct. Arm 1 = separated; arm 0 = same-block. Integer observed in 0..16, correct in 0..observed. Include every randomized participant, including those with no test response. Do not upload names or raw participant identifiers. Scoring must be generated from the locked answer key; the script does not check source-trial validity or ethics compliance.

## Locked analysis candidate

With complete primary responses, calculate the equal-weight four-stratum difference and a two-sided Monte Carlo randomization p-value under the sharp no-effect null, preserving the number allocated to each arm in each stratum (9999 draws; fixed seed). The plus-one convention prevents zero p-values. The inference assumes actual exchangeable randomization within the four strata and no interference. Report a conservative stratified Neyman variance estimate, normal 95% interval, raw stratum results and all allocated counts. This approximate interval is not exact small-sample inference; predeclare the final choice with the statistician. At least two allocated participants per arm and stratum are required by the prototype.

When any primary responses are missing, report worst-case lower/upper bounds over all allocated participants by treating each missing binary response as either incorrect or correct. Do not silently substitute complete-case inference. A prespecified missing-outcome confirmatory procedure needs institutional methods review and a sensitivity analysis. Missingness may be informative. Retain all participants and count missing responses in their allocated arm.

A separate known-rule calibration experiment must test equivalence with a predeclared meaningful margin; the mathematical identity of the generator is not evidence that humans interpret the cues equivalently. Full cue-pattern calibration should be reported. The current planning table gives approximate TOST power at a true difference of zero, margin ±5 percentage points, two one-sided alpha .05; it is not an implemented calibration significance test. Human equivalence failure precludes a matched-known-meaning interpretation, even if there is an arm difference.

## Power sensitivity

Use m=16 conflict trials, hypothesized control accuracy .5, candidate arm effect delta, and exchangeable within-person trial correlation rho. The participant mean variance is p(1-p)(1+(m-1)rho)/m under that planning model. The number per arm uses the usual two-sided alpha .05 normal approximation and 80% power, rounded upward to a multiple of four. The design is sensitive to rho; do not treat 16 responses from one person as 16 participants. Power must be finalized from an independent pilot and a minimum meaningful effect set without reference to favorable pilot effects. Inflate for attrition and multiple confirmatory tests where applicable. No empirical effect estimates are substituted from simulated observers.

Run node rc122/analysis_lock.js --qa to reproduce the synthetic test suite and sensitivity table. For a future approved complete pseudonymous aggregate file run node rc122/analysis_lock.js file.json. Do not use the script alone as a complete statistical analysis pipeline. Independent statistical and psycholinguistic review is still required.
