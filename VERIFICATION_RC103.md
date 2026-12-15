# RC103 — verification record (16 December 2026)

**123 declarations compiled and passed the kernel axiom audit**: 115 in the main project plus eight in RC101. The first successful formal commit was `0c6a7335654473ed5a42d6fccf0baf0005b5d2e4b3bf2d14c0e45fc44d3b9273`, [Lean run 49673861428](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49673861428). Its original artifact is archived in `verification/RC103/lean_audit.zip` (artifact 16943270832, SHA256 `072893d37107bb2177e9d58a993490c23741289fad7c303943a0b9c64efdd388`). The exact checkout commit is recorded inside. Only the standard allowed Lean axioms were found; no proof escapes.

At code commit `b615c91a876f82bd15d010847f445c9a0c85bbde040812e453cc2e6ad2238577` all four triggered workflows completed successfully:

| Workflow | Run | Result |
|---|---|---|
| Lean build and axiom audit | [49674342783](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49674342783) | success |
| Exact RC96–RC103 regression and manifest | [49674342779](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49674342779) | success |
| Pinned RC100 raw replay | [49674342909](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49674342909) | success |
| External UD diagnostic | [49674343023](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/49674343023) | success |

The external aggregate artifact `verification/RC103/ud_metrics.zip` (artifact 16941728916, SHA256 `ffb9cc06a3c64339a6093ac337d805191f76763358209faf1c92f7c46481e64c`) contains `rc103/ud_results.json`. Both source commits were pinned and checked. No raw text redistributed. The earlier RC102 refit certificate remains valid at its own commit; it is not asserted to have rerun at RC103. New exact checks: 2,270 (1,320 categorical, 540 binary, 400 entailment, 10 Blackwell). These are finite synthetic checks, not participant data. Subsequent documentation-only archive commits do not change the audited formal statements; their CI status is separate.

**Scope:** categorical retention and reconstruction, nested-label TV, category inverse, RC102 finite phase and witnesses, and previously listed declarations. Full general manuscript coverage remains incomplete. Neither priority nor independent peer review is certified by these runs.
