# RC191 — finite full-class acquisition formalization candidate

RC190 exact replay passed run 50067800384, and the unchanged prior library passed Lean run 50067800386. All five RC190 workflows succeeded.

The new module Formal/RC191Acquisition.lean adds 14 candidate declarations without changing previous declarations:
- finite truth masks, distinctness, correspondence to the original two targets, exact 11-class quotient, 16-way identification, minimum TV 1/4 and attainment;
- no real matrix composition from same-block to separated; no nonnegative matrix composition in reverse, hence neither stochastic garbling exists;
- equal unnormalized iid sequence likelihood for arbitrary finite list length under the two targets; algebraic exact half accuracy under equal target laws and complementary target truth on a conflict count.

The original RC115 cue numbering puts the first signal in the LOW bit, whereas RC190 printed the first signal in the HIGH bit. This is just an output permutation. The RC191 proofs use RC115 directly; no change of physical model.

Scope: masks enumerate the 16 count truth functions by binary representation; the module's finite classification is about these masks, not every function on arbitrary scenes. The probability normalization and statistical interpretation remain as in RC115/RC190. The equal-law lemma assumes the response procedure and test metadata are shared across targets; it is not an empirical behavioral theorem. Bayesian consistency, actual human perception, transfer to unseen counts, and lexical selection remain analytical or empirical. Do not equate finite enumeration with discovery or independent review.

Expanded main audit target 476; confirmed count remains 462 until the full compiler/axiom run returns. No proof escapes, no new trusted axioms. No human data or recruitment.

RC193: all 14 candidates certified in aggregate 476+8. [Final certificate](../rc193/FINAL_CERTIFICATE.md).
