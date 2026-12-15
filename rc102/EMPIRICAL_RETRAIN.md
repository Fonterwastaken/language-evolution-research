# RC102 retraining sensitivity (protocol and scope)

Reanalysis uses exactly the three public Git blobs in SOURCE_HASHES.tsv, checked byte-for-byte before processing. It retains the RC100 prediction algorithms and compares them under actual refitting, not merely resampling fixed predictions. The initial workflow must pass before any numbers are reported.

## NLI

Two prespecified sensitivity analyses: (1) exclude the 1,058-row giant connected component completely from both train and test, refit nested class correction in 30 randomized grouped five-fold partitions of the remaining 1,374 rows and 249 components; (2) keep that giant component as a fixed test set and bootstrap the remaining 249 training components with replacement 100 times, performing fresh grouped tuning and model fit within each training bootstrap. All duplicated copies of any group stay in a single fold. A no-bootstrap refit on the remaining data is also reported. Compare context, NB0, nested correction, nested without factivity, and nested without both factivity and expert main semantic class. Other annotations remain and may contain semantic information; this is not a text-only baseline. Store fold sizes and full aggregate accuracies/macro-F1; quantiles are descriptive ranges across correlated splits or training resamples, not independent-sample confidence intervals. Fixed test-component results do not quantify uncertainty across new components or populations.

## Morphology

Original source/model/fold seed is checked against every recorded full-corpus mask count. Refit across 12 salted group-fold partitions of suffix length five; examine three additional splits each at lengths three and seven. These are increasingly strict/relaxed proxy grouping choices, not validated lexical families. Preserve ordinary German grammar-rule baseline and matched masks. Report range across refits and grouping choices, not independent-population confidence intervals. The static prediction task still cannot establish cultural transmission or identify a unique learning mechanism.

## Reproduction

`python rc102/retrain.py` with network access, Node 22 and Python. GitHub workflow `retrain-rc102.yml` archives only aggregate derived JSON. No raw corpora or private participant records are redistributed. No new external holdout and no human experiments. Even if every reanalysis is positive, these corpora are not a test of the fee/semantic-transcript mechanism.

## Observed results (15 December 2026)

GitHub Actions [retraining run 49672074812](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49672074812), commit `1ae6f3efdb09621589faf0076ad14882cf7cbbb61328de174b45a23e6200f52c`, completed successfully; all three original Git blob identities verified and all refits executed. Aggregate artifact is archived in `verification/RC102/retraining_metrics.zip`. No raw corpus redistributed.

| NLI macro-F1 (mean) | Giant removed, 30 grouped CV repeats | Giant fixed holdout, 100 training bootstraps |
|---|---:|---:|
| Context | .60015 | .59028 |
| NB0 | .58024 | .60429 |
| Nested class correction | .63931 | .68786 |
| Without factivity | .45438 | .45177 |
| Without factivity and expert main semantic class | .39777 | .34943 |

Nested−NB0: +.05907 (30/30 positive, min .02956, max .08417); fixed giant holdout training bootstrap +.08357 (89/100 positive, empirical 2.5/97.5 percentiles −.00457 and .15342). These are descriptive resampling results, not an independent-population CI. Accuracy decreases on average under class correction despite higher macro-F1. Expert annotation dependence remains large.

| Morphology model | Suffix 3, 3 runs | Suffix 5, 12 runs | Suffix 7, 3 runs |
|---|---:|---:|---:|
| German cue transform B−A | .09404–.11383 | .04562–.05185 | .04092–.04213 |
| German rule B−A | .13165–.14449 | .06156–.06702 | .05136–.05157 |
| Polish cue transform B−A | −.00509–−.00243 | .00030–.00152 | .00038–.00091 |

The German effect is robust across these split choices but is not unique to the proposed learning model. The small Polish effect changes sign by grouping convention. External validation and experimental causal identification remain open.
