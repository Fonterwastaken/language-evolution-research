# RC166 — actual physical units and review status
RC166 defines the actual prior, scores, public prices, positive/negative margins and equal-prevalence deterministic label contrast. It attempts to prove the scaling identity directly for every finite tree using membership of the actual terminal cells, not by defining physical cost as a multiple of the normalized one. It is a candidate Lean module. The audited RC159 theorem and candidate RC163 IsLeast transfer use this scaling. No claim that RC166 has passed compilation yet.

## Evidence at this checkpoint
- Baseline 397: 384 positively audited. RC161 repaired the only last reported RC149 sum-instantiation error; its new run is not yet a certified result.
- Extended 431: 389 positively audited (384 original + five RC159). RC156/RC157 errors in the prior build were confined to numeral arithmetic; corrections in RC164 require a fresh exact build. RC162/RC163 add 17 new candidates. RC166 adds 12 new candidates, tracked separately from the fixed baseline.
- RC165: 336 exact rational fixtures, 1,008 actual endpoint/midpoint distributions, all passed. This is executable constructive evidence, not formal verification. The constructive proof is in RC165.
- RC160 baseline reproducibility workflows all passed (raw data, two external corpus diagnostics, exact enumeration, review readiness). No new human experiment; the causal intervention is still untested.

## Critical release gates
1. Exact-commit aggregate Lean build, all axiom reports, and RC101 bridge audit. Do not equate the union of per-module audit passes with a full aggregate run.
2. End-to-end proof bridges: known-label Blackwell equivalence and sharp multiway success (Paper 01); arbitrary prime-field basis and constrained schedule attainment (Paper 02); arbitrary independent seed measure-space reduction, actual physical units, general all-optima architecture (Paper 03). Analytic proofs are not identical to kernel-verified statements.
3. Independent expert review and proof-level literature comparison. The related-work screen RC164 distinguishes known machinery from candidate contributions. No priority claim or external endorsement.
4. Human data and preregistration are separate from mathematical publication. No participants or ethics approval in this project. A transparent theoretical preprint may be prepared without human data but must not claim validated psycholinguistic or evolutionary mechanisms.
