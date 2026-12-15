# RC95B–D — exploratory held-out corpus reanalysis
15 December 2026. AI-assisted research; not preregistered or independently reviewed.

## Data, provenance and execution

Actual source records were read through the GitHub connector, and the analysis was executed in JavaScript against those records. The local container could not download the raw datasets (DNS/network restriction). The included Node scripts mirror the executed analysis and pass syntax checks; they have not been independently rerun locally against the original bytes. CSVs are transcribed aggregates of the executed results, not regenerated raw data. Raw corpora are not redistributed. The source Git blob identifiers are pinned; obtain and verify them before replication. No human experiment was conducted.

| Source | Git blob SHA-1 | Scope |
|---|---|---|
| [UniMorph German](https://github.com/unimorph/deu/blob/master/deu) | `6150b616a031acd3ac504d11be80a1a88d4c46c6` | first 60,000 lines |
| [UniMorph Polish](https://github.com/unimorph/pol/blob/master/pol) | `e1d07d3f57fff636467b3a8e1d9e7884a4b156d5` | first 60,000 lines |
| [LingFeatured NLI preprocessed corpus](https://github.com/grant-TraDA/factivity-classification/blob/main/data/17_10_2021/df.csv) | `f652189e937875eae41e347e98209c968e616de3` | all 2,432 records in this release |

UniMorph source repositories specify CC BY-SA 3.0; consult their original license. No redistribution rights for the NLI file were assumed. The UniMorph prefixes are convenience samples, not random representative samples (Polish source order is alphabetically biased). The NLI file is the 2021 preprocessed release, not a later expanded dataset. See Ziembicki, Seweryn and Wróblewska, *Polish natural language inference and factivity*, https://doi.org/10.1017/S1351324923000220. Existing paradigm cell filling research includes Ackerman, Blevins and Malouf (2009), *Parts and wholes: Implicative patterns in inflectional paradigms*, and Ackerman and Malouf (2013), *Morphological organization: the low conditional entropy conjecture*, https://doi.org/10.1353/lan.2013.0054. The present analysis is an exploratory matched-mask comparison, not a reproduction of those studies or an exhaustive modern reinflection benchmark.

## B. Morphology: same marginals, different combinations

Task: predict the dative plural from a known lemma and two of four available cells: 0 genitive singular, 1 dative singular, 2 nominative plural, 3 genitive plural. Schedule A selects 01 or 23 equally; B selects 02 or 13 equally; C selects 03 or 12 equally. Each observes exactly two cells, each cell with probability 1/2. Every eligible test row is evaluated under every mask; averages therefore integrate the schedule exactly. Identical spellings can be redundant, and equal cell exposure is not equal surface-form diversity. We exclude missing/ambiguous forms in the five cells, German unspecified/multiple genders and nonstandard tags; Polish uses the plain noun tags. The lemma is always given. Five folds are determined by FNV-1a hash of the lowercased lemma, so identical normalized lemma strings never cross folds. Related compounds and derivational families may cross folds.

| Diagnostic | German | Polish |
|---|---:|---:|
| Candidate groups with relevant cells | 7,120 | 2,397 |
| Eligible complete unambiguous groups | 4,620 | 2,181 |
| Distinct lowercased lemmas | 4,620 | 2,179 |
| Fold sizes | 915,915,920,927,943 | 458,433,430,424,436 |
| Target edit known in training | 4,558 | 2,124 |
| NOM PL = GEN PL | 4,612 (99.83%) | 20 (0.92%) |

Predictors represent each word form as the longest-common-prefix edit (number deleted, suffix added) relative to lemma. Train-only target edit vocabulary plus unknown category. Unknown edits count as incorrect in exact form accuracy; reported log-loss is pooled edit-category loss, not an unrestricted word-string likelihood. Models: (1) suffix/gender conditional counts with 10 pseudo-counts backed off to global prior (Polish gender not supplied); (2) independent evidence product, combining suffix predictor and two single-cell likelihood-ratio scores; (3) empirical joint cue counts backed off to model 2 with 10 pseudo-counts; (4) German rule adding n to nominative/genitive plural unless already ending in n or s, otherwise back off to suffix predictor. Rule evaluated by exact accuracy only. All categorical models use fixed smoothing, not selected by outer-fold accuracy. These are deliberately simple competitors; the joint predictor is a heuristic motivated by the information question, not a unique implementation or consequence of Paper 02. Rule selection and analysis were exploratory.

| Language/model | A accuracy | B accuracy | B−A (pp) | A loss | B loss |
|---|---:|---:|---:|---:|---:|
| German suffix | 84.31% | 84.31% | 0 | .7381 | .7381 |
| German independent | 90.69% | 97.69% | 7.00 | .5555 | .2888 |
| German joint | 70.14% | 90.39% | 20.25 | 1.0679 | .4256 |
| German rule | 91.60% | 98.90% | 7.29 | — | — |
| Polish suffix | 91.43% | 91.43% | 0 | .7698 | .7698 |
| Polish independent | 96.19% | 96.49% | .30 | .3753 | .3643 |
| Polish joint | 96.17% | 96.47% | .30 | .3742 | .3596 |

C has the same exact accuracy as B in these runs; see CSV for losses. Independent-model paired descriptive approximate 95% intervals for B−A: German [6.47,7.53] pp, Polish [0.12,0.47] pp. Computed across eligible test rows, ignoring dependence from shared training, related lexemes and the two case variants in Polish. These are not population inference or preregistered hypothesis tests.

Interpretation: matched cell marginals do not determine predictive performance even for real inflectional paradigms under artificial masking. Strong contrast in German is consistent with the very high NOM/GEN plural syncretism: B spreads a plural cue across all masks. Polish contrast is much smaller. Neither difference demonstrates a human cognitive effect, a causal cross-language effect, or a historical transmission process. The German hand-coded rule beats the learned models, and joint counts generally lose to independent evidence in German. Polish joint estimates have slightly better log-loss but slightly worse accuracy for B. Thus no general performance advantage for the joint model. These results fit standard conditional predictability and redundancy accounts as well as our schedule interpretation. A future study should match surface diversity as well as cell marginals, withhold target morphological families, use larger/randomly selected samples, compare strong reinflection models and collect learner trajectories before making mechanistic claims.

## C. Semantics: source suitability and replication

Full preprocessed file: 2,432 rows, 334 columns; 2,320 distinct exact premise strings; 304 normalized verb strings (trim/lowercase, not the same definition as the paper's 309 verbs). All labels valid: E=entailment, N=neutral, C=contradiction. Original factivity annotation is an expert feature, not independently measured human prior; possible conceptual dependence on the inference label must be acknowledged.

| Annotated factivity | E | N | C | Total |
|---|---:|---:|---:|---:|
| Factive | 593 | 14 | 0 | 607 |
| Nonfactive | 231 | 1487 | 107 | 1825 |
| Total | 824 | 1501 | 107 | 2432 |

Rule F->E, nonF->N yields 2,080 correct (85.53%) and 352 exceptions (14.47%), reproducing the source's aggregate baseline. The data are annotated natural-language inference pairs, not truth-labelled world scenes, randomized observation channels, trial-level acquisition or experimentally varied action costs. They therefore cannot directly test Paper 01's Blackwell-matching or nested truth-rule theorem, Paper 02's dynamics, or Paper 03's transition. They can test the predictive utility of combinations of annotated features, demonstrate insufficiency of an isolated lexical label, and motivate better stimuli. In particular these data do not establish that the 352 exceptions are violations of semantic factivity; context, embedding, report structure, and annotation categories may account for them.

## D. Held-out model competition

For NLI, all fitted counts use only other folds. Split 1 hashes exact premise strings, which allows a verb to occur on both sides. Split 2 builds connected components of a bipartite graph linking normalized verbs and exact premises (250 components) and assigns the components by deterministic hash. Split 3 greedily balances component sizes, still preventing either exact premise or normalized verb overlap. Fold sizes split 2: 370/233/273/260/1296; split 3: 1058/344/344/343/343. Largest component 1058 rows limits precision. No guarantee against paraphrase or semantic-family overlap. No tuned model selection or independent external test set.

Models: label-frequency baseline; annotated factivity; verb-only; context features (factivity, internal negation, semantic class, sentence type, verb tense and complement tense) as joint count table with factivity backoff; context-only excluding factivity; independent likelihood-ratio combination. Counts smoothed with 10 pseudo-counts. Class metrics reported rather than just accuracy. Main conservative balanced-component split:

| Model | Accuracy | Log-loss | Macro F1 | Exceptions correct (352) | C recall (107) |
|---|---:|---:|---:|---:|---:|
| Prior / new-verb-only | 61.72% | .8054 | .2544 | 14 | 0 |
| Factivity | 85.53% | .4783 | .5743 | 0 | 0 |
| Context without factivity | 68.17% | .7325 | .4057 | 115 | — |
| Independent cues | 87.95% | .3826 | .6023 | 83 | 1/107 |
| Full context/backoff | 88.28% | .3634 | .5983 | 78 | 0 |

Full-context improvement over factivity: 67/2432 = 2.75 pp, log-loss improvement .11485. Exploratory cluster-sandwich intervals for these differences: [.00518,.04992] accuracy, [.07237,.15733] loss; one large component and overlapping training samples make inferential interpretation unsafe. Hash-component sensitivity: full context 88.32%, log-loss .3646; premise-only: 89.31%, .3312. Lexeme-only is 86.64% with premise-only split, collapsing to the 61.72% majority baseline when verbs are withheld. This is a useful leakage diagnostic. Full context predicts no contradictions in the conservative split; independent predicts only one of 107 correctly. This is not a robust semantic inference system. Published source benchmarks use other splits/model classes and are not directly comparable.

A separate artificial matched-feature mask test uses f=factivity, n=negation, c=semantic class, t=sentence type. A averages fn and ct; B averages fc and nt; C averages ft and nc. In the balanced-component split, accuracy A=3731/4864=76.71%, B=3672/4864=75.49%, C=3748/4864=77.06%; log-loss A=.60765, B=.59006, C=.60888. Same marginals, different performance; ordering depends on scoring rule. No intrinsic schedule advantage in every context. This is a classifier ablation, not actual learner exposure or semantic evidence equivalence. The joint full-context model beats independent by log-loss and accuracy but loses slightly on macro F1 and correctly classified exceptions. No established unique mechanism or state-of-the-art result.

## Publication implications

- Paper 01: present NLI as a separate limited diagnostic and motivate entailment/contradiction controls, not evidence for the matched Blackwell theorem.
- Paper 02: include the corpus-based matched-mask result as a practical motivation and the generalized MAP theorem as a formal extension; retain the distinction between static completion and cultural transmission.
- Paper 03: no empirical test of the price-of-composition mechanism here; retain the theoretical status and proposed controlled experiment.
- COMBO: partial bridges are plausible, not identification of one causal theory. No claim of breakthrough or comprehensive account of linguistic evolution.
