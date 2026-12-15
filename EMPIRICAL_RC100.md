# RC100 — source replay and clustered uncertainty

## Scope and provenance

Actual new executions in RC100: all three historical raw Git blobs fetched via the GitHub connector, SHA-1 recomputed on UTF-8 bytes with the Git object header, and matching pinned byte counts and SHA values in SOURCE_HASHES.tsv. Source identities: German 18,932,560 bytes; Polish 6,666,265 bytes; NLI 2,170,392 bytes. Analyses executed on the full connector-returned strings, using the same model/fold logic as RC96 plus the new cluster bootstrap and ablation. All 30 full-corpus all-stratum mask correct counts (German 18; Polish 12), and all six previous NLI confusion matrices (54 cells) agree exactly with RC96. The historical prefix runs were not rerun in RC100. No human observations, no synthetic substitution for corpus data. Local DNS still blocks raw Git downloads; the local Node counterparts passed syntax and synthetic software integration checks, not a local replay on these raw files. RC100_results.json records selected outputs of the actual connector execution; scripts/replay_rc100.py checks those outputs and additional historical strata on a network-enabled runner. No GitHub Actions run claimed.

## Estimands and uncertainty

All estimates are exploratory. Each corpus is a convenience collection, and all predictions are out-of-fold on the historical partition, not a prospective independent test set. Resample whole clusters with replacement, keeping the paired outcomes for all models/arms and recomputing the target statistic in each of 4,000 draws. Uniform cluster resampling with the original number of clusters; observation-weighted pooled statistic, not equal cluster weighting. Fixed PRNG seed 100, unsigned 32-bit LCG multiplier 1664525 and increment 1013904223; percentile endpoints at floor(.025*(B-1)) and floor(.975*(B-1)) in sorted draws. These are nominal 95% descriptive bootstrap intervals **conditional on the existing fitted out-of-fold predictions**, not a full retraining uncertainty analysis, simultaneous confidence set, or guaranteed population interval. They do not account for model development on the same corpus, model-selection uncertainty outside the nested grid, cross-fold model dependence, unknown higher-order cluster dependence or nonrepresentative sampling. No post hoc significance tests or claims of equivalence; no p-values.

## Morphology (Paper 02)

Full source held-out proxy-family split. As RC96, both arms observe exactly two cells with the same per-cell marginal inclusion; A masks 01 and 23; B masks 02 and 13. For lemma/group i, paired contrast d_i=(b02+b13-a01-a23)/2, with each value a correctness indicator. The same row contributes both arms. Bootstrap unit is the lowercased final five characters of the lemma, grouping all associated entries; this is a proxy for morphological family, not a genuine etymological family or proof of lexical independence. Train/test share no identical suffix-5 string; shorter suffixes deliberately can overlap. No claim that all semantic or inflectional family overlap was removed. German 6,220 clusters (largest 121 entries); Polish 4,768 (largest 62).

| Contrast | Point difference, pp | Nominal 95% bootstrap interval, pp |
|---|---:|---:|
| German cue transform B − A | 4.7383 | [4.2479, 5.2726] |
| German grammar rule B − A | 6.2470 | [5.6568, 6.8700] |
| German rule B − cue transform B | 0.4280 | [0.0495, 0.8183] |
| Polish cue transform B − A | 0.0835 | [−0.0453, 0.2117] |

German fold effects (numerators 313,292,319,293,344; denominators twice 3375,3229,3002,3608,3258) are all positive. Polish fold numerators 3,−3,3,5,3 (denominators twice 1426,1244,1296,1403,1217). German contrast is entirely in the plural-syncretic stratum (16,438/16,472 groups); all 34 four-distinct groups have identical perfect performance, a very small selected stratum, not evidence for a true null. Polish four-distinct 21/(2*3539)=0.2967 pp; remainder −10/(2*3047)=−0.1641 pp. No formal subgroup inference. The German grammar competitor is better under B and has a larger schedule effect; the Polish result is compatible with a small negative or positive effect in this conditional analysis. These static prediction results do not identify learning temperature, iterated learning, MAP, or a mechanism unique to the theory. Equal feature marginals do not equalize number of distinct surface forms.

## NLI (Paper 01)

All 2,432 records in 250 connected components formed by normalized verb and exact premise. The five fold sizes 1058/344/344/343/343 replicate. The largest component is 1,058 records (43.50% of all data) and constitutes the first fold alone. Component-level paired bootstrap with fixed predictions. Inner tuning uses only other folds. New ablation drops the expert factivity feature and separately reselects alpha within each outer training set; all five ablation choices are 0.5. This is a sensitivity analysis, not a causal isolation of factivity or removal of all semantically related annotations.

| Model | Accuracy | Macro F1 | Contradiction recall | Contradiction precision |
|---|---:|---:|---:|---:|
| Rule | .855263 | .574319 | 0 | undefined |
| Context | .882813 | .598283 | 0 | undefined |
| Independent, alpha=0 | .879523 | .602349 | .009346 | .25 |
| Fixed alpha=.5 | .869243 | .689292 | .289720 | .258333 |
| Fixed alpha=1 | .799342 | .675088 | .691589 | .177458 |
| Nested | .856908 | .715786 | .551402 | .265766 |
| Nested without factivity | .676809 | .490102 | .158879 | .173469 |

Nested absolute macro-F1 bootstrap [.662949,.737670], accuracy [.818306,.877070], contradiction recall [.394737,.655172], precision [.164948,.371901]. Paired nested minus alpha=0: accuracy −.022615 [−.042400,.006431]; macro F1 +.113436 [.065316,.138439]; contradiction recall +.542056 [.384615,.646552]. Precision delta interval [−.690647,.310638] based on 3,937 draws where both denominators nonzero (63 undefined, excluded; not imputed). Ablated minus nested: accuracy −.180099 [−.227964,−.126859]; macro F1 −.225684 [−.271750,−.127735]. Absolute rule/context contradiction precision is undefined (no predicted contradictions), not zero.

Largest-component sensitivity: after excluding its held-out predictions, nested macro-F1 .699882 versus independent .595147 (delta +.104735); accuracy .847162 versus .863901. Nested recall .475410 and precision .261261 on remainder. This is deletion from evaluation only, not a retrained leave-largest-component-out experiment. On that largest component nested F1 .735289 versus independent .611653. Equal-fold mean and pooled F1 are different quantities. Do not treat 2,432 observations as independent. One giant cluster makes conventional bootstrap calibration questionable, even with 250 components. The drop after removal of expert factivity is a major limitation: this classifier does not establish semantic acquisition or an independently measured prior. Remaining features may also encode label-related expert information. The datasets do not provide matched world-scene truth channels.

## Paper 03 and publication boundary

Neither source contains randomized information-access prices, chosen predicate inventories, lookup policies and independent literal truth judgments. No empirical confirmation of the lexical phase theorem or a joint language-origin theory follows. No new prospective corpus or participants, no true external holdout, no full retraining uncertainty. The RC100 source replay and conditional uncertainty analysis are complete within this scope; stronger empirical gates remain open.

## Replay

Run `python scripts/test_rc100_fixtures.py` for local synthetic integration checks (not evidence). Run `python scripts/replay_rc100.py` on a network-enabled Node 22/Python 3.12 environment to fetch pinned bytes and assert reference counts/intervals. Workflow `replay-data.yml` has a manual dispatch for both historical and RC100 replay and uploads no raw datasets. Raw corpora are not redistributed. The source pin protects against silent data changes, not against bias or rights restrictions. Results were generated through the GitHub connector rather than local Node; exact parity on real source files via the bundled scripts has not yet been observed.
