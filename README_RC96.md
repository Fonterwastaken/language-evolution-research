# RC96 research checkpoint

Read `HANDOFF.md` for current status. `MATHEMATICS_RC96.md` contains analytical proofs; `AUDIT_RC96.md` records claim boundaries and novelty search; `EMPIRICAL_RC96.md` describes actual connector runs and restrictions. Three updated Markdown manuscripts and COMBO link to supplements. Original RC95 ZIP is unmodified. Raw data are not included.

## Exact verification (Python standard library)
```
python verify_rc96.py
python verify_soft.py
python verify_lexical.py
python verify_bridge.py
```
Expected totals 36796, 3564+900, 421, 384. Outputs are exact fractions. For original tests unzip RC95_original.zip, run `python verify_map.py`, then `cd rc94_rerun && python verify_rc94.py`.

## Corpus reproducibility (Node 18+)
Obtain exact pinned source blobs listed in `SOURCE_HASHES.tsv`, using the source repositories under their original licenses. Standard Git API blob response requires base64 decoding if downloaded via API. The following scripts independently check the raw bytes' Git blob SHA-1:
```
node morphology_full.mjs /path/to/deu deu > deu.json
node morphology_full.mjs /path/to/pol pol > pol.json
node NLI_nested.mjs /path/to/df.csv > nli.json
```
Compare to recorded principal mask counts and NLI result JSON. Local direct network access failed; new scripts syntax-check only in local container, whereas their algorithm bodies ran on actual complete data in connector environment. SOURCE_HASHES records successful Git-header hashes of reconstructed UTF-8 strings. No raw-data redistribution or external verification claimed.
