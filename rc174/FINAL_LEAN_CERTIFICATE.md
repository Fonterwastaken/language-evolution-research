# RC174 — final certificate for the frozen 449 declarations

The complete Lean build and axiom audit passed at RC172 commit `e92fad4d63e36a974827e66e831abe369e912ef0905212e5795d710c7f387fc0`, on 2026-12-16 at 11:11:52 UTC. [Workflow 49781809289](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49781809289), job 153366689648. All five workflows at the certified commit passed. Lean 4.19.0. No new theorem names, weakened hypotheses or changes to the audit rules were made. RC173 has identical Lean source, toolchain, dependency lock, audit scripts and Lean workflow, confirmed by Git blob IDs. Its four reproduction workflows also passed; its redundant full Lean build is a separate run. This certificate refers to the exact RC172 compiler result, not a future commit.

## Final evidence

- 449/449 main declarations, 55 modules; 8/8 separate RC101 bridges.
- Full aggregate build successful, source coverage and axiom audit successful; every named axiom report was parsed against the fixed list. Only propext, Classical.choice and Quot.sound are allowed. No sorryAx.
- All fourteen formerly outstanding RC166 declarations have compiler evidence, including actual_feasible_iff and exact_actual_frontier.
- [Machine-readable certificate](certificate.json) records every axiom list, exact compiler commit and formal source blob IDs.

## Scope

The frozen Lean library is complete. This verifies the actual statements encoded in Lean, including the arbitrary finite-tree, single shared dictionary physical frontier, not unrestricted noisy or scene-dependent randomized policies. RC168's measure-theoretic lemmas assume measurable representatives and preservation of per-seed totals; the history-to-representative argument remains analytical. Other analytical results include the full Blackwell equivalence/multiway attainment, general fixed-budget schedule construction and the general all-optima architecture phase theorem. Manuscript-to-theorem scope audit, independent expert review, theorem-level priority and prospective human experiments remain separate gates. The certificate is not a claim of a proven general theory of language evolution.
