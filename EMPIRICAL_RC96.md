# RC96 — verified source access, full-corpus sensitivity and imbalanced NLI

AI-assisted exploratory research; not preregistered. The three historical Git blobs were independently fetched through the GitHub connector, UTF-8 reconstructed and hashed with Git's blob header (`blob <byte length>\0`). All three hashes matched the pinned identifiers. A SHA-1 implementation was self-checked on the standard `abc` vector before hashing. The actual corpus analyses were executed on the full connector-returned strings, using the algorithms in the included `.mjs` files (with a local Node input/hash-check wrapper). Direct local download remains blocked by DNS, so these copies have not been independently executed on local raw files. The tables here and CSV/JSON are recorded aggregates from the connector execution. No corpus text is redistributed. Obtain the data under their original terms. No new participants.

| Repository | Exact Git blob SHA-1 | UTF-8 bytes | Match |
|---|---|---:|---|
| unimorph/deu | 6150b616a031acd3ac504d11be80a1a88d4c46c6 | 18,932,560 | yes |
| unimorph/pol | e1d07d3f57fff636467b3a8e1d9e7884a4b156d5 | 6,666,265 | yes |
| grant-TraDA/factivity-classification | f652189e937875eae41e347e98209c968e616de3 | 2,170,392 | yes |

## 1. Morphology (Paper 02)

Full files, not only first 60,000 lines. Same eligibility criteria, same target and masks as RC95: dative plural from lemma plus two cells (genitive singular, dative singular, nominative plural, genitive plural). A=01/23; B=02/13; C=03/12. Each mask scored for each test group. Fixed budget two and identical marginal inclusion 1/2. Full-file folds group by lowercased lemma's last five characters (FNV-1a modulo 5); this ensures equal suffix-5 strings do not cross folds, and is only a proxy for morphological family separation, not a validated etymological split. A prefix sensitivity with normalized lemma split confirms the original eligibility and fold counts. Corpus source is a convenience collection; the full blob is not a representative sample of a language. Surface-form diversity can differ even when cell marginals match.

| | German | Polish |
|---|---:|---:|
| Source rows/lines | 519,143 | 201,024 |
| Candidate groups | 25,696 | 7,343 |
| Eligible groups | 16,472 | 6,586 |
| Distinct lowercased lemmas | 16,469 | 6,578 |
| NOM.PL=GEN.PL | 16,438 | 110 |
| All four observed cells distinct | 34 | 3,539 |
| Full fold sizes | 3375,3229,3002,3608,3258 | 1426,1244,1296,1403,1217 |
| RC95 prefix eligible (recovered) | 4,620 | 2,181 |

New competitors (trained only on training folds): modal longest-common-prefix edits from lemma to target, keyed by gender and last 4/2 characters with gender/global backoff; and direct single-cue transformations from each available surface form to target, keyed by cell, gender and last 4/2/1 characters with backoff. Choose most specific key with at least 5 training examples (fallback global per type); choose the candidate with highest training modal relative frequency among the lemma and two visible cues, with fixed order for ties. This is a simple heuristic competitor, not claimed calibrated probabilities or a novel architecture. German deterministic rule from RC95 (plural cue + n unless ending in n/s, back off to new suffix predictor when no plural). New suffix baseline differs from RC95, so this is not a numerical reproduction of all RC95 model predictions.

| Full held-out proxy-family split | A | B | B−A (pp) |
|---|---:|---:|---:|
| German suffix | 86.48% | 86.48% | 0.00 |
| German direct transformation | 93.81% | 98.55% | +4.74 |
| German rule | 92.73% | 98.97% | +6.25 |
| Polish suffix | 89.39% | 89.39% | 0.00 |
| Polish direct transformation | 97.13% | 97.21% | +0.08 |

The German direct-transform contrast in the 16,438 plural-syncretic groups is +4.75 pp; German rule +6.26 pp. In the 34 groups with all four forms distinct the three models have 100% under both arms (tiny and selected stratum). This does not isolate a causal redundancy effect; it strongly suggests that the broad aggregate contrast is explainable by availability of a plural cue and ordinary grammar. In Polish, the 3,539 all-distinct groups have +0.30 pp for direct transform, while the other 3,047 have −0.16 pp. In the old prefix split the new direct transformation yields +6.10 pp German and −0.64 pp Polish, further establishing model/sample sensitivity. The best B score in German remains the grammatical rule. The new transformation competitor improves substantially over the original joint-count heuristic in RC95, but this comparison is across different split and sample conditions and not a head-to-head significance test. These are exploratory estimates, no population confidence intervals or independent prospective test. Stronger neural reinflection benchmarks, true family grouping, exposure diversity matching and psycholinguistic trajectories remain open. No static corpus result identifies learning temperature, MAP, or cultural mechanisms.

Raw per-mask correct counts for principal results/strata are in `morphology_counts.csv`; `morphology_full_results.csv` adds exact denominator-based A/B/C scores. The local script emits every available stratum, more than the recorded subset.

## 2. NLI (Paper 01)

Recomputed on the exact historical 2,432-row, 334-column file. Connected-component groups link normalized verbs and exact premises; all records from one component share the outer fold. Greedy size balancing yields 250 groups with folds 1058/344/344/343/343; one component is large. Features from RC95: factivity, negation, semantic class, sentence type, verb tense and complement tense. Factiveness is an expert annotation, not an independently measured prior; possible conceptual dependence on label remains. Contextual and independent-evidence scores reproduce RC95 balanced-component baseline exactly. New decision rule uses independent-evidence predicted scores divided by training class prior to power α∈{0,0.5,1}. Fit categorical model on outer train; choose α only by pooled macro F1 on the other four folds in an inner leave-one-fold-out analysis; then evaluate the held-out outer fold. One outer fold chooses α=1; four choose 0.5. Fixed grid chosen for this exploratory follow-up. It is not a fresh blind confirmatory test of the underlying theory, and feature and grid selection may reflect prior dataset knowledge. Adjusted scores are decision scores, not calibrated posterior probabilities.

| Model | Accuracy | Macro F1 | Contradiction detected |
|---|---:|---:|---:|
| Factivity rule | 85.53% | .5743 | 0/107 |
| Full-context RC95 count model | 88.28% | .5983 | 0/107 |
| Independent evidence, α=0 | 87.95% | .6023 | 1/107 |
| Fixed α=.5 | 86.92% | .6893 | 31/107 |
| Fixed α=1 | 79.93% | .6751 | 74/107 |
| Inner-selected α | 85.69% | .7158 | 59/107 |

Nested model confusion matrix rows true C/E/N, columns predicted C/E/N:

```
59   0   48
22 704   98
141 39 1321
```

Contradiction recall 55.14%, precision 59/222=26.58%. Thus rare-class detection improves dramatically, but false alarms remain high and overall accuracy falls 2.59 pp vs the contextual model. Macro F1 improves by .1175 vs contextual model and .1134 vs original independent model. This demonstrates that prior decision rules and class imbalance matter; it does not demonstrate a new theory of factivity or meaning. NLI source data remain unsuitable for direct Blackwell-matching or acquisition tests. An external held-out corpus and participant studies are required before generalization.

## 3. Reproducibility and boundaries

- Actual connector execution from SHA-verified decoded text; no fabricated corpus records or synthetic substitution.
- Local Node scripts require original Git blobs and check SHA before processing; `node --check` passes, but local raw-data execution is still unverified due to DNS. Independent third-party replication remains outstanding.
- Exact original RC95 baseline NLI rule/context/independent counts recovered; morphology eligibility recovered but original statistical model scores not fully rerun locally. New analysis uses different predictors and larger/proxy-family-split corpus.
- No inference to human acquisition, historical origin, temperature, or architecture phase from these resources.
