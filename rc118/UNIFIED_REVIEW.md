# Information-constrained semantic learning, transmission and representation

**Consolidated synthesis for independent review.** This is a joint mathematical research program with prospective linguistic hypotheses. It is not a validated theory of language evolution.

## Common question

The statistical information available for using a known word need not determine the information available for discovering that word's meaning. Does the joint observation law, rather than only individual exposure or predictive accuracy, affect acquisition and persistence of distinctions? Can resource constraints change which distinctions an optimal code exposes?

## Three linked mathematical results

1. **Acquisition.** [Consolidated Paper 01](../PAPER_01_REVIEW_RC118.md) compares full known-label experiments. For n independent fair signs and fixed posterior magnitude theta, every normalized cut-distance profile is realizable iff theta<=binom(n-1,floor((n-1)/2))/2^(n-1). At equidistant pair profile d, one-trial equal-prior multiway success has the sharp interval from RC112. The quantifier design instantiates an exact two-candidate contrast on a common restrictor.
2. **Transmission.** [Consolidated Paper 02](../PAPER_02_REVIEW_RC118.md) computes the posterior-return operator spectrum. Under fair product prior and known independent bit noise, the Walsh eigenvalue is a^|S| times containment of S in the observed mask. With exogenous temporally coupled masks, replace products of averaged eigenvalues by joint containment probabilities across rounds. General finite-field measurement noise uses syndrome conditioning. The common prior is still stationary.
3. **Representation.** [Consolidated Paper 03](../PAPER_03_REVIEW_RC118.md) restricts acquisition to a fixed reusable query inventory and complete observable trace. The decision fee model and the regret/TV model are different. The latter exhibits a parametric jump and sharp storage threshold; the capacity theorem requires a full observable transcript, not merely a final action.

## Common mathematical bridge

For the same finite scene law p, channel Q and contrast h=b-d with |h|<=1, let m(Z)=E[h(X)|Z]. The two joint labelled laws have TV V=E|m|. Equal-prior Bayes error e=(1-V)/2. The posterior-return quadratic energy is E[m²], because X and X' are conditionally independent given Z. Thus V²<=Q_energy<=V by Jensen and |m|²<=|m|. If A is a deterministic function of Z, the energy difference is E[(m(Z)-E[h|A])²] by the tower property. A forced extra information witness with zero action-conditioned contrast therefore gives positive return energy.

This links precisely specified experiments; it does not imply that different priors, hypotheses or learning procedures share their spectra. Nor does it identify a causal historical mechanism, lexicalize an optimized predicate automatically, or derive all semantic universals without assumptions.

## Empirical evidence and falsification

Public human quantifier-learning data: 372 participants, 395 sensitivity, original bytes and corrected aggregates independently replayed. Count-specific history is predictive. The structured Boolean count-rule model does not consistently beat a flat prior and is worse than a per-count beta model. This is a useful negative result. No causal matched-channel intervention is present in those data. Existing corpus diagnostics do not identify generational dynamics. The primary proposed study randomizes exact matched known-meaning channels while holding target rule fixed and tests unseen full scenes without feedback. Calibration equivalence, generalization, alternative learning models and preregistration are separate gates. The pilot interface is offline QA only. No human recruitment or ethics approval.

## How to review

Check the strongest narrow mathematical statements independently of the linguistic interpretation. Compare their assumptions to the original prior art cited in each paper and PRIORITY_UPDATE.md. Check all definitions, endpoint witnesses, quantifiers, hidden randomization, normalization and model restrictions. Report a counterexample or equivalence with a known theorem instead of treating test counts as scientific endorsement. The original verified RC110/RC115B statements and new pending RC118 modules must be distinguished. Independent expert sign-off and author verification/disclosure are outstanding. No claim of global priority or breakthrough.
