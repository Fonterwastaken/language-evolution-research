# Knowing a word is not the same as learning what it means

**Konrad Spyrka — short mathematical note for review, 17 December 2026.** Developed with substantial AI assistance. Conditional mathematical results, not independently reviewed.

## The question

Suppose two learners see partial evidence. If each can predict the truth of a sentence equally well once its meaning is known, must the evidence be equally useful for discovering that meaning? No. The two tasks are different statistical experiments.

## 1. Four scenes: a counterexample you can check by hand

Five circles are visible only at test time. During training, the number k of blue circles is hidden and is uniformly distributed over 1, 2, 3, 4. A new expression has one of two meanings:

| Blue circles k | f: at most two | g: between two and three |
|---:|:---:|:---:|
| 1 | true | false |
| 2 | true | true |
| 3 | false | true |
| 4 | false | false |

Both meanings are true half the time. The learner receives a pair of binary cues z and the truth label y. Compare two channels, with rows k=1,2,3,4 and columns z=00,01,10,11. Entries below are probabilities multiplied by 16.

| k | Channel A | Channel B |
|---:|:---:|:---:|
| 1 | 4,4,4,4 | 3,1,9,3 |
| 2 | 0,0,8,8 | 1,3,3,9 |
| 3 | 4,4,4,4 | 3,9,1,3 |
| 4 | 8,8,0,0 | 9,3,3,1 |

**What these numbers mean.** In A, the first cue is the common truth when f and g agree, otherwise a fair coin. The second is independent noise. In B, each cue reports one of the two truths with an independent 25% error rate. Every row sums to 16. The four cue pairs are equally frequent in both channels.

### Claim 1: the known-meaning experiments match

For f or g, the four joint probabilities P(z,y=true), multiplied by 64, are:
- A, either meaning: (4,4,12,12);
- B, f: (4,4,12,12);
- B, g: (4,12,4,12).

The probabilities for y=false are obtained by subtracting each entry from 16, because z is uniform. Thus all three joint laws match after a possible swap of the two cue coordinates. In each, one cue predicts y at 75% accuracy and the other is independent fair padding. This is stronger than equality of accuracy: the individual binary experiments are equivalent by a relabeling of observations.

### Claim 2: learning the meaning can nevertheless differ

In A the entire joint law (z,y) is identical under f and g. Consequently any number of independent examples has identical likelihood under either target. No procedure, including a randomized learner, can distinguish them above chance on average under equal target priors. On test counts 1 and 3, their correct answers are opposite, so the mean conflict-test accuracy is exactly 1/2 for any response rule using only target-independent information.

In B the joint laws differ. Their total variation distance is half the sum of absolute differences: two positive-label entries differ by 8/64 and two negative-label entries by 8/64. Thus TV=1/4 and the optimal one-example identification accuracy is (1+TV)/2=5/8. This identity follows by summing the larger of the two equally weighted likelihoods at each observed outcome. Repeated examples accumulate evidence.

### Claim 3: this is not just two nominated candidates

For any truth table q on the four counts, P(z,y=true)=q^T K/4, where K is the displayed probability matrix. In A, rows 1 and 3 are identical and equal the average of rows 2 and 4. Equality of labelled laws is equivalent to equality of the two integers q1+q3+2q4 and q1+q3+2q2. Enumerating four binary entries gives 11 distinct classes among the 16 tables. In B, K is a permutation of the rows of the tensor square of the invertible matrix [[3,1],[1,3]]/4, so all 16 tables yield different labelled laws. The minimum pairwise TV is 1/4 (finite enumeration; attained by f and g). A also cannot be garbled into B because equal rows would remain equal; B cannot be garbled into A because all entries of B are positive whereas each column of A has a positive and a zero entry. The full scene channels are Blackwell incomparable.

## 2. A general theorem: how strong can matched information be?

Let X1,...,Xn be independent fair signs. A common observation Z must satisfy E[Xi|Z]=theta Vi(Z) for all i, where each Vi is a sign and 0<theta<=1. This means each known-label experiment is a binary symmetric channel of accuracy (1+theta)/2 up to irrelevant additional information. Indeed, the posterior depends only on Vi, which is fair, so projecting Z to Vi and sampling Z conditional on Vi give the two reverse simulations.

Define the normalized separation of candidate i from j as TV(Law(Z,Xi),Law(Z,Xj))/theta. By conditioning on Z, this is precisely Pr(Vi differs from Vj): if posterior signs agree the conditional laws coincide, otherwise their TV is theta. Thus every normalized separation profile is a mixture of binary cuts (a binary cut assigns each index to one of two sides).

**Theorem.** Every mixture of binary cuts on n indices can be realized by such a common observation if and only if

    theta <= c_n = binom(n-1, floor((n-1)/2)) / 2^(n-1).

The guarantee is simultaneous over all desired profiles, not an upper bound for each individual profile.

**Proof — why more is impossible.** The all-zero cut profile is among the required profiles. In this case Vi=Vj almost surely for every pair, and conditional Jensen gives

    n theta = E|E[sum Xi | Z]| <= E|sum Xi| = n c_n.

For the last identity let M be the majority sign of the Xi, breaking ties with a fair coin. By symmetry E[Xi M]=E|sum Xi|/n. Conditional on the sum of the other n-1 signs, E[Xi M] is 1 if that sum is 0, 1/2 if it is ±1, and 0 otherwise. Counting the corresponding binomial probabilities yields c_n.

**Proof — how to attain every profile.** Draw a desired cut vector v independently of X, with its prescribed mixture weight. Compute the fair-tie majority M of v1 X1,...,vn Xn. Symmetry gives E[Xi|v,M]=c_n vi M. Flip M independently with probability (1-theta/c_n)/2, obtaining T; reveal Z=(v,T). Then E[Xi|Z]=theta vi T. Multiplying all signs by T never changes which pairs are separated. Therefore this construction realizes the selected cut and hence the specified mixture, at the same individual strength theta. QED.

For example, n=4 gives c_4=3/8, so every cut profile is feasible with individual accuracy at most 11/16 in the universal guarantee. Some particular profiles are feasible at higher strength.

## What to check as a reviewer

Is the exact universal realizability threshold equivalent to a known common-signal feasibility theorem? Is the full-scene interpretation of the four-count example correct? The classical ingredients (binary posterior sufficiency, majority correlations, cut mixtures) are not claimed as new.

**Limits.** Four supported counts are not all possible scenes. An arbitrary rule on unseen counts cannot be identified without extra information or assumptions. The result is about an engineered observation mechanism, not a proof of a human learning bias or the origin of semantic universals. No new human data.

Further reading: [full manuscript](../PAPER_01_REVIEW_RC118.md), [formal certificate](../rc193/FINAL_CERTIFICATE.md), [finite acquisition proof and exact data](../rc190/ACQUISITION.md), [quota-balanced experiment](../rc194/QUOTA_EXPERIMENT.md). The certificate covers named Lean statements, not automatically every analytical paragraph above.
