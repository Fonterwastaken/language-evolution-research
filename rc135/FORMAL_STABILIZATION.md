# RC135 formal stabilization

No new theorem declarations. Git tree comparison against successful RC112–117 Lean commit ee5bf31be34c46960fb618b9bd921e14de7bd55da107020a7783e5fedbd1a477 shows all earlier theorem source modules unchanged. Nine modules were added after the verified baseline. Static declaration-preservation and proof-escape checks on the four edited modules passed; this is not compilation.

Proof repairs: split endpoint equalities into arithmetic goals in RC122, make noninjective contradiction explicit, use positive-multiplier cancellation and nonlinear normalization, replace fragile nested simp rewrites in hidden-seed TV and weighted storage gap proofs with explicit sum congruences. No theorem statements changed. Earlier RC118 parser and beta-reduction fixes retained.

CI: 48 of the most recent 50 runs were queued at inspection. Six workflows active on this branch now have per-workflow, per-ref concurrency grouping, keeping only the latest pending run while allowing a running check to finish. This does not retroactively cancel jobs launched before grouping. No triggers, tests, integrity checks, axiom allowlist or exact-checkout assertions removed. Connector cannot cancel existing queued runs; local Lean/Lake and network access to GitHub unavailable. New full build required.

Remaining general proof obligations: arbitrary-n majority realization and binomial identity, finite-field duality and quotient grouping, normalization of arbitrary terminating policies to finite nonredundant query trees, manuscript-to-formal-definition equivalences. Do not equate green compilation of encoded statements with these missing bridges. No independent review, priority or empirical result implied.
