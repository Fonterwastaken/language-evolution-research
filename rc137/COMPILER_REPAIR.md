# RC137 compiler-driven repairs

Run 49755719309, job 153277907852, commit c32dcdbc7d25d2686e243e7957d1c5b7e5f2047ba3b0184f857c6a928c3cc863 completed with failure. Source coverage and toolchain installation passed. Build errors:
- RC122Posterior.lean:19:29 and :19:46, inverse identities for additive translation, unsolved by abel.
- RC118Parametric.lean:43:4, 24 occurrences of failed equational theorem generation for pos; 12 consequent arithmetic failures at :43:39.

Repairs at current RC136 source: use direct additive cancellation lemmas instead of abel for the translation equivalence. Replace the nested Nat pattern match in pos by equivalent equality tests so the equational theorem compiler does not need to resolve rational constants in overlapping pattern branches. The margins for every natural scene index are unchanged. No theorem statements or audit requirements changed.

Partial build evidence:
- ⚠ [6682/6688] Built Formal.RC119Frontier
- ✔ [6684/6688] Built Formal.RC118Storage
These are observations from the older build, not a complete axiom audit or a pass on the current commit. Dependent modules may still have errors. New exact-commit build required. No new declarations added.

Restored the exact RC119Frontier source from the observed successful module build in job 153277907852. All three theorem statements match the later version exactly; only untested tactic edits were reverted. RC118Storage is also byte-identical to the module that compiled in that job. Both modules still require the complete axiom audit on the final revision. No change to theorem count.
