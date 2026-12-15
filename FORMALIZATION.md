# RC98 formalization scope — not compiled

This iteration expands the candidate Lean 4 project from 6 to 46 theorem declarations (including supporting lemmas), split into five proof modules. The mathematical statements are in Lean syntax and have proof scripts. **No Lean kernel compilation or GitHub Actions run has occurred.** The current environment has no `lean`, `lake`, `elan`, or `gh`; DNS access to github.com failed. The proposed public repository `Fonterwastaken/linguistics-matched-experiments` returned HTTP 404 through the connected GitHub account. The connector provides repository writes but no create-repository operation. No unrelated repository was modified. Do not claim a green build or verified proofs on the strength of the source gate or Python checks.

| Module | Declarations | Scope |
|---|---:|---|
| `Core.lean` | 6 | RC97 elementary algebra, explicit asymmetric example |
| `Identification.lean` | 15 | finite Bayes risk, agreement and affinity bounds, actual four-outcome one-trial experiment, recursively defined collapsed risk and strict distance monotonicity, finite absolute-mean bound |
| `Transmission.lean` | 12 | binary stationary law, symmetric-orbit sign, finite kernel positivity, prior invariance, conditional full-support MAP threshold with ties, weighted drift |
| `Lexical.lean` | 9 | conditional quantitative fee bounds, finite price integration, sharp harmonic crossing algebra |
| `Bridge.lean` | 4 | finite weighted Jensen, posterior collision bounds, symmetric-block recovery recurrence |

## What the proof scripts do and do not establish

The scope below refers to intended theorem statements, not to compiler-certified results. `stationary_MAP_threshold` makes the existence of a normalized stationary distribution explicit as a hypothesis; it does not prove that existence or uniqueness. Its teacher channel is full-support and its learner has positive probability exactly on the MAP maximizing set. The extrema are supplied with proofs of attainment and upper bounds. The model-level theorem is therefore not a mere assumption of the target threshold. The quotient-code model and covering radius identity still require formalization.

`orbit_sign` treats effective likelihood distortion `s` as the input and proves the single-orbit stationary sign conditional on its positive denominator. It does not derive `s=L^β`, the parity-specific cosh expression, orbit decomposition, or the full matched-mask construction. `posterior_stationary` derives prior invariance from a normalized joint factorization, not from an assumed invariant prior.

`mixedRisk` is a recursively defined collapsed mixture. Its exact connection to the independent joint likelihood for arbitrary sample length, equivalence to the binomial sum, and monotonicity of the underlying informative-trial Bayes risk are not encoded; exact finite enumerations in `verify_rc98.py` are separate regression checks. The strict result is conditional on the informative risk sequence being nonincreasing and e(1)<e(0).

`harmonic_fee_upper` uses genuinely finite weighted price sums and the tent height hypotheses. The all-inventory decision-tree optimization, proof that the adjacent matching is optimal, measurable policies for atomless prices, and full phase theorem are not encoded. `boundary_fee_bound` assumes the boundary optimum and truncation bound; it proves the strict fee inequality, not the existence of the boundary optimum.

`acquisition_collision_bridge` proves the finite posterior moment inequalities from normalized weights and actual maxima, and `recovery_closed_form` solves the symmetric return recurrence. The derivation of the recurrence from the full hypothesis chain and its block symmetry is not yet encoded.

## CI and trust boundary

Lean and Mathlib v4.19.0 retained from RC97. A transitive Lake manifest has not been generated, because Lake is unavailable here. GitHub Actions runs all exact regression scripts plus the source gate, and a separate Lean job builds the entire root module then prints kernel axiom dependencies for **every** declared theorem. The checker requires a report for each declaration, allows only `propext`, `Classical.choice`, and `Quot.sound`, and rejects admitted proofs and unsafe declarations in source. No report is synthesized locally. The actual Actions outcome is the only acceptable evidence of a green build.

Commands after installing elan:

```sh
python scripts/check_lean_source.py
lake update
lake exe cache get
lake build Formal
set -o pipefail
lake env lean Formal/Audit.lean 2>&1 | tee lean-axioms.log
python scripts/check_lean_source.py lean-axioms.log
```

The first compile may expose parser errors, tactic failures, or version-specific Mathlib API differences; no local typechecking claim is made. Record the actual commit SHA, workflow URL, and generated Lake manifest before citing a successful run. No theorem is classified as kernel-verified until its statement and dependency report are checked.

## RC101 integration update
The historical RC98 status above is superseded for infrastructure only: the public repo is now created, and CI can fetch the exact commit via SHA-256-aware checkout. Lean 4.19.0 installation was observed; candidate compilation and axiom audit must be confirmed from actual CI. Eight RC101 candidate declarations are added separately. The all-claim coverage ledger remains open.

## Observed compiler result
See VERIFICATION_RC101.md: 46 RC98 + 8 RC101 declarations compiled and passed kernel axiom audit at the stated commit. The historical limitations of the encoded mathematical statements remain in force. The Lake manifest was recovered from the actual successful run.
