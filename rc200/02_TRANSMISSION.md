# Equal exposure does not imply equal transmission

**Konrad Spyrka — short mathematical note for review, 17 December 2026.** Developed with substantial AI assistance. Conditional mathematical results, not independently reviewed.

## The question

Two groups of learners receive the same number of examples of every form. Does this mean that relationships between forms are transmitted equally well? Not necessarily: which forms are observed together matters.

## 1. A four-form example

There are four binary forms A,B,C,D. Initially all four signs are independent and fair. Each learner sees exactly two forms, and reconstructs the other two by fair independent guesses. The learner's reconstruction becomes the next teacher.

| Schedule | Half of learners observe | Other half observe |
|---|---|---|
| Paired | A and B | C and D |
| Crossed | A and C | B and D |

Both schedules give every individual form exposure 1/2, and both use exactly two observations. Yet the relationship AB is transmitted differently.

Define AB as the product of the signs A and B: +1 means agreement and -1 disagreement. In the paired schedule AB survives unchanged with probability 1/2; otherwise the unobserved fair signs have mean product zero. In the crossed schedule at least one of A or B is always unobserved, so the expected next-generation product is zero. Starting from a fixed assignment with AB=+1, the expected product after t independent generations is 2^(-t) in the paired schedule and 0 in the crossed schedule. This is an exact expectation, not the probability that a specific learner remembers both forms.

With symmetric observation noise of accuracy q and exact posterior resampling, let a=(2q-1)^2. The two expectations become (a^2/2)^t and 0. For q=.9, a=.64 and the one-generation coefficient is .2048 rather than .5.

## 2. General spectral statement

Let X be a vector of n fair independent signs under the common learner prior. An observation mask O is drawn independently of X; each observed coordinate is passed through independent symmetric noise of accuracy q. The learner knows O and samples a new vector X' from the exact posterior. Let K_P be the expectation operator for the teacher-to-learner transition when the mask law is P.

For a subset S, define chi_S(x)=product of x_i for i in S. Then

    K_P chi_S = a^|S| Pr_P(S subset O) chi_S.

**Proof.** If even one coordinate of S is absent, its posterior sign is independently fair, hence the expected product is zero. For an observed sign, conditional on its original value, the forward observation and posterior draw multiply the mean by (2q-1) twice. Conditional on the mask these draws are independent, so each observed coordinate contributes a times its original sign. Average over masks. This proves the identity. The characters chi_S are orthonormal: products of two different characters contain an unpaired independent fair sign, whose mean is zero, while a character squared is one. There are 2^n characters, hence they form a basis.

The empty subset has eigenvalue 1. For a singleton the eigenvalue is simply a times its individual exposure. Larger subsets depend on joint exposure, which singleton marginals do not specify.

## 3. Exact largest possible difference

Fix the same inclusion probability p for every coordinate in both schedules. For a subset S of size s, put

    L_s = max(0, s p - s + 1),  U_s = p.

The largest possible difference between t-generation expectation operators, in the L2 norm under the uniform prior, is

    max over 2 <= s <= n of a^(s t) (U_s^t - L_s^t).

**Proof.** Containment in a singleton gives the upper bound Pr(S subset O)<=p; the union bound on the missing coordinates gives the lower bound L_s. For the upper endpoint observe all of S together with probability p, or none. For the lower endpoint draw the number observed in S from the two integers adjacent to sp, with mean sp, then choose a uniform subset of that size. The probability of observing all s is exactly max(0,sp-s+1). Outside S draw independent inclusion bits of probability p. These constructions meet every individual inclusion constraint. Since both operators are diagonal in the same orthonormal basis, the norm of their t-step difference is the largest absolute discrepancy of eigenvalues raised to t; constant and singleton modes cancel. Choose a maximizing subset and its endpoint schedules to attain the bound. QED.

### Exactly b observations per learner

If every mask contains exactly b coordinates, with 0<b<n and p=b/n, the same norm formula holds with zero endpoints for s>b and, for s<=b,

    ell = max(0,b-n+s)
    L_s = max(0,sp-s+1)
    U_s = (sp-ell)/(s-ell).

**Proof.** The integer J=|O intersect S| lies between ell and s and has mean sp. Pointwise J>=ell+(s-ell)1[J=s] and J<=s-1+1[J=s], giving the bounds. For the upper endpoint mix ell and s with the required mean; for the lower mix adjacent integers around sp. At each chosen J, sample uniform subsets of sizes J inside S and b-J outside. The inclusion probabilities are E[J]/s=p and (b-E[J])/(n-s)=p, respectively. This attains each endpoint, and the same diagonal argument applies. The cases b=0,n have only one schedule and diameter zero. QED.

## 4. What this does not prove

All these transition kernels share the uniform stationary law. One direct proof: if the teacher is distributed according to the learner's prior, generating data and sampling from the posterior reproduces that prior after averaging over data. The kernels can have different transient behavior while sharing a stationary law. There is no claim here that they produce different historical language equilibria. Nor does an L2 operator diameter equal a total-variation diameter.

The practical experiment must separate reconstruction of missing forms from learning an unknown shared inflectional relation. Those are different estimands. See the [concrete 16-stem proposal](../rc189/PARADIGM_PILOT.md); it is not participant evidence.

**Review question.** Are the sharp matched-exposure norm comparisons (including fixed-budget and unequal-marginal extensions) already known in blocked Gibbs sampling, extremal probability or transmission theory? The posterior-sampling stationarity and Walsh basis are established mathematics, not new discoveries.

Further reading: [full manuscript, including unequal marginals and correlated measurements](../PAPER_02_REVIEW_RC118.md), [constructive attainment](../rc165/CONSTRUCTIVE_ATTAINMENT.md), [formal certificate](../rc193/FINAL_CERTIFICATE.md). No new human data or independent validation.
