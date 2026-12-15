# RC104 — independent semantic diagnostic on CommitmentBank

This analysis is exploratory, not a reproduction of Polish LingFeatured NLI or a human language acquisition experiment. CommitmentBank contains 1,200 English discourses with speaker commitment ratings for embedded propositions under entailment-cancelling operators. Source: de Marneffe, Simons & Tonhauser (2019), *The CommitmentBank: Investigating projection in naturally occurring discourse*, https://github.com/mcdm/CommitmentBank. Pinned commit `14ea91f56e3575b011d28fca5c37a1f5e92769b7`, source Git blob `2888245bbbd955279d55be614e05b348bce1949c`; verified byte SHA256 `e06d30b2e197fe88b9917c049c534df74d35d37eddb2a55f6e7112c56e016401`. Only aggregate outputs are archived, not source text or judgments. No explicit repository license located; redistribution not assumed.

## Design

Target is the item-average commitment rating on [−3,3]. Inputs: provided lexical factivity category, human-rated context plausibility `mean.noTarget`, embedding operator. Complete-case rule retained 733/1200 items (36 verb groups, BNC 632, WSJ 101) and excluded 467 lacking at least one required value. Missingness may be selective; do not generalize to all 1,200. 20 seeded five-fold grouped splits hold out entire verb identities, train ridge models (fixed penalty 1, no test tuning), and compare mean absolute error and RMSE. The context plausibility and factivity variables are supplied annotations, not information recovered automatically from raw text. The 2,000 verb-cluster bootstrap replicates use fixed held-out predictions of split 0; they omit full refitting and participant-level uncertainty. Repeated refits measure split sensitivity, not an independent population confidence interval.

| Model | Mean held-out MAE | RMSE |
|---|---:|---:|
| Training mean | 1.3070 | 1.5526 |
| Context only | 1.2515 | 1.4979 |
| Embedding only | 1.2666 | 1.5193 |
| Factivity only | 1.0767 | 1.3436 |
| Context + embedding | 1.2200 | 1.4696 |
| Factivity + embedding | 1.0030 | 1.2590 |
| All three | 0.9810 | 1.2302 |

Full minus context+embedding MAE averages −0.2391, range −0.2898 to −0.1971 over splits, split-0 conditional bootstrap interval [−0.3792,−0.0661]. Full minus factivity+embedding averages −0.0220, range [−0.0265,−0.0167], conditional interval [−0.0426,−0.0058]. Thus factivity is a strong *given* predictor and context annotation adds modest incremental information. Leave-genre-out (not verb-disjoint) reverses the incremental MAE gain of context in WSJ: 0.7038 without context, 0.7167 with context; BNC improves 1.0188 to 0.9892. Retain the negative result. Do not equate projection ratings with truth-condition entailment, or claim these models outperform existing benchmark methods. The ordinary factivity/context relationship is already central to the original dataset's purpose; this is a robustness diagnostic for the interpretation of our NLI analysis, not a novel scientific discovery.

The earlier Polish NLI and morphology analyses remain distinct tasks; no direct pooled effect or cross-language quantitative replication is claimed. The result strengthens the case for controlling annotated lexical information and context, not a unique learning mechanism. See code `rc104/commitmentbank.py` and aggregate `rc104/commitmentbank_results.json`. [Observed successful workflow](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49677440691).
