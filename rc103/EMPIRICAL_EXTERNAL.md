# RC103 — independent-corpus diagnostic for inflectional predictability

This analysis asks whether an observed form helps predict another form of the same lemma, beyond a lemma-ending baseline, in annotated running text rather than UniMorph paradigm lists. It is an exploratory external-corpus diagnostic, not validation of a human learning mechanism or the causal effect of exposure overlap. The treebanks are independent sources from the original UniMorph data; lexical overlap with UniMorph is not excluded and no claim of an independent population is made.

## Reproduction

`python rc103/ud_validation.py` fetches the exact Universal Dependencies v2.17 commits:
- German-GSD: `02f0333fe0a87d4faa83a6352ad5b2b4a1c8b991` (292,756 syntactic words; https://universaldependencies.org/treebanks/de_gsd/index.html; CC BY-SA 4.0).
- Polish-LFG: `9a0be46202ce87f0a507f427c52594c863a197e2` (130,967 syntactic words; https://universaldependencies.org/treebanks/pl_lfg/index.html; GPL v3 per source LICENSE.txt).

Train/dev/test are pooled as observational data, then regrouped into new five-fold splits by lemma suffix of length 3, 5 or 7, three seeded greedy assignments each. Thus this is not evaluation on the official held-out split. Exclude non-NOUN, ambiguous case or number, empty-node and multiword rows. Select the most common attested lowercased form of each lemma/case/number cell, tie by lexicographic order. Only lemmas with both cells observed are eligible, introducing availability bias. Represent inflection by longest-common-prefix deletion length plus replacement suffix. Baseline is a fixed backed-off lemma-ending frequency model; augmentation adds the source cell edit, using a count threshold of five and global smoothing for log loss. Source/target cells, features, three seeds and grouping lengths are coded in the script. Neither learner model estimates η² directly. Conditional cluster percentiles are fixed-prediction resamples, not independent-population CIs or full retraining uncertainty. Sparse unseen edits map to one novel class for log loss (not a probability for each possible spelling). No raw text or per-lemma forms are redistributed. Aggregate artifact includes original file byte sizes and SHA-256 hashes.

## Observed results

[Run 49674343023](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49674343023) passed at `b615c91a876f82bd15d010847f445c9a0c85bbde040812e453cc2e6ad2238577`. Both exact source commits were checked. First prespecified grouping (suffix 5, seed 103) results, accuracy proportions:

| Language | Source→target | Paired lemmas | Baseline | Augmented | Δ percentage points | Conditional cluster percentiles (pp) |
|---|---|---:|---:|---:|---:|---:|
| German | Gen.Sg→Dat.Sg | 927 | .9655 | .9773 | +1.19 | [0.40,2.09] |
| German | Nom.Pl→Gen.Pl | 396 | .5581 | .8561 | +29.80 | [24.05,36.04] |
| German | Nom.Sg→Nom.Pl | 842 | .6010 | .6033 | +0.24 | [−1.05,1.43] |
| Polish | Gen.Sg→Dat.Sg | 98 | .3878 | .5612 | +17.35 | [9.28,25.51] |
| Polish | Nom.Pl→Gen.Pl | 384 | .6979 | .6536 | −4.43 | [−7.55,−1.57] |
| Polish | Nom.Sg→Nom.Pl | 435 | .6736 | .6736 | 0 | [0,0] |

Across nine grouping/split choices German Gen.Sg→Dat.Sg Δ+0.43 to +1.62 pp; Nom.Pl→Gen.Pl +23.74 to +42.68 pp; Nom.Sg→Nom.Pl −0.48 to +0.36 pp. Polish Gen.Sg→Dat.Sg +17.35 to +24.49 pp (only 98 lemmas); Nom.Pl→Gen.Pl −4.43 to +1.56 pp; Nom.Sg→Nom.Pl identically zero. The primary table is exploratory (six directed comparisons, no corrected significance testing). Report all of them, including negative values. Polish Nom.Pl→Gen.Pl shows improved log loss despite reduced top-1 accuracy in the primary split, illustrating dependence on metric. No evidence that this simple augmentation is uniquely optimal or a human learning process.

## Observational co-exposure

Partition each source split into nonoverlapping blocks of 500 or 2,000 syntactic words, dropping incomplete trailing blocks; these are synthetic corpus windows, not actual learner histories or necessarily coherent documents. For each eligible lemma, record whether each cell occurs in a block and both occur; average p,q,c and c−pq over lemmas. At 2,000-word windows, German Nom.Pl→Gen.Pl (396 lemmas, 145 blocks) gives mean source inclusion .02139, target .01275, joint .000784, mean within-lemma c−pq .000374. Polish Gen.Sg→Dat.Sg (98 lemmas, 64 blocks) gives .06888, .02408, .004145, .001288. Dependence is positive on average in these examples, but selection on both cells being attested and corpus genre prohibit population-level claims. Average c−pq is not average c minus the product of mean marginals. The data motivate measuring whole-training-set exposure rather than assuming independent observations; they do not supply a prior, learned dependence, actual cultural generations or an experimentally matched schedule contrast. `ud_results.json` includes all paired exposures, log losses and hashes.

## Review gate

This closes only the limited question of an external *morphological predictability diagnostic* and running-text co-exposure proxy. NLI external semantic replication, independent annotation judgments, calibrated η², and an actual randomized participant/chain experiment remain open. No task-cost or inventory-learning hypothesis is validated by these corpora. Paper 02 should present these results as motivating diagnostics, not support for a unique model of cultural evolution.
