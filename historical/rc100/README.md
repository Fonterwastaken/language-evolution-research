# RC99 research review update

Internal adversarial audit, not external review. See RC99_PROOF_AUDIT.md, PRIORITY_RC99.md, EXTERNAL_REVIEW_RC99.md and RC99_TEST_LOG.txt. No Lean compiler execution.

# Matched experiments, cultural transmission, and lexical inventories — RC98

Research drafts for critical review (15 December 2026), Konrad Spyrka. Extensively AI-assisted. **Not peer-reviewed; not Lean-certified; no prospective human evidence.** The three papers are separate conditional mathematical models, not a proven unified account of language evolution.

- [Paper 01](PAPER_01.md): matched predictive experiments and semantic identification.
- [Paper 02](PAPER_02.md): matched exposure, transient transmission, MAP and powered-posterior dynamics.
- [Paper 03](PAPER_03.md): adaptive lexical inventories and a cost transition.
- [RC97 proofs](MATHEMATICS_RC97.md), [prior proofs](MATHEMATICS_RC96.md), [audit](PUBLICATION_GATE.md), [empirical audit](EMPIRICAL_RC97.md), [experimental addendum](EXPERIMENTS_RC97.md).
- [Formalization scope](FORMALIZATION.md); [claim-level coverage](RC98_COVERAGE.md); [handoff](HANDOFF.md).

## Reproduction and formal verification

Run `python verify_rc96.py`, `python verify_soft.py`, `python verify_lexical.py`, `python verify_bridge.py`, `python verify_rc97.py`, and `python verify_rc98.py`. RC98 ran 11,578 additional exact rational checks and reran 61,695 RC96/97 checks. Assertion counts are not counts of theorems or independent empirical evidence.

Lean source is pinned to Lean/mathlib v4.19.0. There are 46 candidate theorem declarations, split into five modules. `python scripts/check_lean_source.py` validates source/audit coverage only. See `FORMALIZATION.md` for actual compilation and axiom-report commands. **No Lean kernel compilation or Actions run has occurred; full manuscript formalization remains incomplete.** The workflow runs on push, PR and manual dispatch, but there is no verified public target repository yet. No green badge is supplied.

Empirical replay: `python scripts/replay_data.py` (Node 22, network required). Source Git blob hashes and counts are pinned; raw third-party data are not redistributed. The replay workflow is manually triggered in Actions; it has not been run here. The full private/local checkpoint preserves RC95/96 historical archives separately. Public-release files intentionally omit those historical binary archives and raw data, pending rights/privacy review. No license for original materials is asserted without author approval.

## RC100 empirical replay

[RC100 empirical report](EMPIRICAL_RC100.md) and [recorded outputs](RC100_results.json) document new source replay, cluster bootstrap and NLI ablation. `python scripts/test_rc100_fixtures.py` tests the local wrappers on artificial software fixtures; `python scripts/replay_rc100.py` asserts the historical raw-byte results when network is available. See the report for conditional rather than population uncertainty, actual connector execution and untested local network replay. No new independent participant data.
