# RC188 — repair exact compiler failures without expanding mathematical scope

The RC186 build run 49925310293, job 153874460430, completed with failure. It reported only the following defects in Formal/RC186CountPhases.lean:
- real division in gain2 and gain3 requires noncomputable definitions (lines 8 and 20);
- the adjacent token sequence ≤max in the conclusions of two_optimum and four_upper is parsed as a Matroid notation followed by the unknown identifier ax (lines 58 and 109). Insert a space to express the intended real inequality ≤ max.

All four source fixes are applied. No proof hypothesis is weakened, no intended conclusion is changed, and no new theorem is added. Source coverage remains 462 main declarations and 56 modules. Partial audit reported 186 additional declarations (263 original baseline +186 =449), but the failed RC186 module cannot receive aggregate certification. The exact RC185 build independently certified the same 449+8 earlier declarations. RC186 exact regression run 49925310356 passed.

A new compiler run is required. Do not mark the 13 candidate declarations complete until the full aggregate build and axiom audit succeed. No change to the trusted axiom set or audit script. RC187 adds only reproducible numerical diagnostics and review documentation.

Remaining review gates: exact compiler result; external proof critique and priority; general intermediate-noise classification beyond d=4 is not claimed; new human data to test perceptual and selection hypotheses. No publication or email is sent in RC188.

Final result: the repaired RC188 commit passed aggregate Lean and axiom audit. See [RC189](../rc189/FINAL_CERTIFICATE.md).
