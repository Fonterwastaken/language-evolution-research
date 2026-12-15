# RC102 retraining sensitivity (protocol and scope)

Reanalysis uses exactly the three public Git blobs in SOURCE_HASHES.tsv, checked byte-for-byte before processing. It retains the RC100 prediction algorithms and compares them under actual refitting, not merely resampling fixed predictions. The initial workflow must pass before any numbers are reported.

## NLI

Two prespecified sensitivity analyses: (1) exclude the 1,058-row giant connected component completely from both train and test, refit nested class correction in 30 randomized grouped five-fold partitions of the remaining 1,374 rows and 249 components; (2) keep that giant component as a fixed test set and bootstrap the remaining 249 training components with replacement 100 times, performing fresh grouped tuning and model fit within each training bootstrap. All duplicated copies of any group stay in a single fold. A no-bootstrap refit on the remaining data is also reported. Compare context, NB0, nested correction, nested without factivity, and nested without both factivity and expert main semantic class. Other annotations remain and may contain semantic information; this is not a text-only baseline. Store fold sizes and full aggregate accuracies/macro-F1; quantiles are descriptive ranges across correlated splits or training resamples, not independent-sample confidence intervals. Fixed test-component results do not quantify uncertainty across new components or populations.

## Morphology

Original source/model/fold seed is checked against every recorded full-corpus mask count. Refit across 12 salted group-fold partitions of suffix length five; examine three additional splits each at lengths three and seven. These are increasingly strict/relaxed proxy grouping choices, not validated lexical families. Preserve ordinary German grammar-rule baseline and matched masks. Report range across refits and grouping choices, not independent-population confidence intervals. The static prediction task still cannot establish cultural transmission or identify a unique learning mechanism.

## Reproduction

`python rc102/retrain.py` with network access, Node 22 and Python. GitHub workflow `retrain-rc102.yml` archives only aggregate derived JSON. No raw corpora or private participant records are redistributed. No new external holdout and no human experiments. Even if every reanalysis is positive, these corpora are not a test of the fee/semantic-transcript mechanism.
