# Review brief — matched exposure and transient paradigm retention

Konrad Spyrka | AI-assisted independent research draft | 16 December 2026

**Question for the reviewer:** Is a matched-marginal exposure contrast useful for studying the transmission of linguistic structure, and which of its precise mathematical statements are already known?

## The smallest model

A learner sees one training set, containing a random subset of two paradigm cells. The two forms (X,Y) have an arbitrary finite joint prior π. Their marginal inclusion probabilities are p and q; joint inclusion is c. The schedule is independent of the teacher's forms, and the learner knows the schedule and posterior-samples the full paradigm under π. In the noiseless setting the operator is K=cI+(p−c)P_X+(q−c)P_Y+(1−p−q+c)P_0. These are familiar heat-bath/conditional expectation operators; we do not claim their invention. The prior is stationary; return to it requires ergodicity. The model concerns persistence, not the origin of the prior.

For centered f(X) with nonzero variance, define η²=Var(E[f(X)|Y])/Var(f(X)). Exact normalized lag-one autocorrelation is R=p+(q−c)η². At fixed p and q, the range of possible R across schedules has length [min(p,q)−max(0,p+q−1)]η². The inequality for a target r is η²≥(r−p)/(q−c) when q>c. This holds for arbitrary finite categorical cells. The model separates direct exposure and generalization and distinguishes knowing a dependence from learning it. When π is unknown, joint exposure may be necessary to discover dependence; we do not infer the same sign.

In the fair two-sign example with correlation ρ and p=q, nonconstant modes X+Y, X−Y and XY−ρ have eigenvalues p+(p−c)ρ, p−(p−c)ρ and c. Therefore overlapping observations preserve interaction differently from the shared mode. For independent labels, Paper 02 derives the exact matched-singleton operator diameter and additional sharp matched-schedule TV results. The binary spectrum and projection methods are classical; candidate novelty is the specific matched-marginal extrema and experimental controls, not Gibbs sampling itself.

## Empirical relevance (not a test of transmission)

Independent German-GSD and Polish-LFG running-text analyses estimate how one observed inflection can help predict another for held-out lemma groups. In one fixed split, German nominative plural→genitive plural gains 29.80 pp, while Polish genitive singular→dative singular gains 17.35 pp (98 lemmas); Polish nominative plural→genitive plural loses 4.43 pp. Results vary with grouping. The ordinary German grammatical baseline was also strong in the earlier UniMorph diagnostic. The new data measure attested form predictability, not participant behavior or the model's η². They motivate calibrating dependence cell-by-cell. Corpus windows only proxy co-exposure; no claim that they equal training sets.

## What the proof and experiments do not establish

The finite Bayesian channel, one-step retention identity, posterior-category reconstruction, and normalized four-scene phase are supported by Lean declarations. The full general spectral/coding manuscript and arbitrary-price phase theorem are not all mechanized. The written proofs and exact synthetic checks are available. No human experiments, independent mathematical review, or worldwide priority clearance. The author must independently understand and verify all arguments and disclose the AI contribution.

## Specific questions

- Is there a prior theorem on the exact sharp operator/TV diameter over observation-schedule laws constrained to equal inclusion marginals? We have identified Gibbs/heat-bath and two-projection work, but the priority search is nonexhaustive.
- Is the full training set a sensible observation unit in an artificial inflection experiment? Which kinds of paradigms make learned dependence and known dependence separable?
- Can the proposed contrast be calibrated without changing token count, target frequency, learner prior or perceptual salience? What measure of dependence would be realistic?

Read `PAPER_02.md`, `rc103/RESEARCH_RC103.md`, `rc103/EMPIRICAL_EXTERNAL.md` and `VERIFICATION_RC103.md`. Code: https://github.com/Fonterwastaken/language-evolution-research. A targeted critical review of one theorem is more useful than approval of all three manuscripts at once.

## RC104 follow-up: discovering a class versus using a known dependence

A separate hierarchical toy model makes the distinction explicit. A fair latent class H∈{−1,+1} determines the correlation Hρ of two individually fair forms. Single-cell observations reveal nothing about H; co-observing both gives a binary symmetric parity observation. At joint inclusion c, class posterior transmission has eigenvalue cρ², whereas known-dependence target retention is p+(q−c)ρ². The overlap effects have opposite signs for these different estimands. See [RC104 proof](../rc104/RESEARCH_RC104.md) §B. This motivates separate known-class and class-discovery arms; neither was measured in humans.
