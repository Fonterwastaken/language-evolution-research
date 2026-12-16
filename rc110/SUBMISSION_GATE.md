# RC110 submission gate

## Scope to submit

Working title: Fixed reusable Boolean tests: discontinuous information frontiers and storage separation.

Main claims: the exact parameter-family discontinuity, the complete optimal-inventory classification near entry under strict conditions, general finite binary-task storage separation including equal-prevalence stochastic labels, and the balanced deterministic-label counterexample. Supporting theorems: hidden-seed reduction, finite-envelope criterion, worst-case balanced excess for deterministic perfect transcripts. The acquisition-to-posterior-energy bridge is a synthesis identity, not a new general data-augmentation theorem.

The principal note and its supplement provide the assumptions and analytic proofs. This is a standalone candidate mathematical contribution; it does not depend on fitting human data or asserting the origin of linguistic universals.

## Reproduce

From repository root, use Node.js and the pinned Lean toolchain:

    sha256sum -c SHA256SUMS.txt
    node rc110/verify_family.js
    node rc110/verify_architectures.js
    python3 scripts/check_lean_source.py
    lake build
    lake env lean Formal/Audit.lean

The new enumerations were executed during RC110 with exact bounded integer arithmetic. The workflow compares fresh output against the committed JSON. The new Lean theorem exact_frontier targets the original normalized RC109 example; compilation must be verified at the relevant commit before claiming it. Analytic family and general task statements are not yet fully mechanized. No publication or external referee clearance has occurred.

## Referee questions

1. Is a fixed reusable inventory with visible transcript sufficiently different from standard constrained data release to support a separate contribution?
2. Are independent coins and full trace observation exactly enough for the hidden-seed equivalence, including redundant queries?
3. Is every endpoint witness legal, and are all cases in the all-optima theorem exhausted?
4. Is the equal-prevalence distinction between stochastic and deterministic labels correctly stated?
5. Does any earlier theorem imply the parameter-family jump or storage threshold under an equivalent model?

## Prior literature / claims boundary

Compare Wang, Basciftci & Ishwar (arXiv:1710.09295), Rassouli & Gündüz (arXiv:1801.02505), Erdemir, Dragotti & Gündüz (arXiv:2102.08308), and Blackwell's comparison of experiments. The earlier literature already includes restricted inputs, TV privacy-utility optimization, active sensing and experiment comparison. Available abstracts establish these precedents, not a completed theorem-level priority audit. No world-first claim is justified from the search alone.

## Status

Candidate manuscript available for expert scrutiny. Not a certified breakthrough. External review and theorem-level priority assessment are open. Empirical evaluation is required only for a linguistic interpretation, not for the standalone mathematical result. Papers 01 and 02 remain separate and not fully mechanized.
