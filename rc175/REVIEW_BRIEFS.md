# Three short mathematical review targets (RC175)

These are conditional model results, with extensive AI assistance; not independently reviewed. The fixed library certificate is [RC174](../rc174/FINAL_LEAN_CERTIFICATE.md). Please identify an error, a known equivalent theorem, or a more natural formulation. Each topic can be reviewed independently.

## 1. Common observation and semantic identification

Let X be n independent fair signs; a common observation Z must give each coordinate exactly the same binary symmetric experiment of strength theta up to Blackwell equivalence. Normalize pairwise labelled-law TV by theta. Every cut-polytope profile is realizable iff 0<theta<=2^(1-n) binom(n-1,floor((n-1)/2)). Necessity: the zero profile makes all posterior signs identical; conditional Jensen bounds n theta by the absolute sum moment of n signs. Sufficiency: mix cuts and use randomly tied majority after multiplying signs by the selected cut, then independently degrade the output to strength theta. See [Paper 01](../PAPER_01_REVIEW_RC118.md), §8 and §9. Classical majority and Blackwell principles are acknowledged. Question: is the sharp universal threshold already a known common-signal feasibility theorem?

## 2. Matched exposure and transient transmission

In a fair independent binary product model, with observed mask O and independent symmetric noise of accuracy q, posterior resampling has Walsh eigenvalues (2q-1)^(2|S|) P(S⊆O). The stationary law is common. For fixed inclusion marginals p_i and budget b, the sharp containment endpoints in Paper 02 §7 give the exact operator diameter at horizon t by maximizing the difference of endpoint powers times the noise factor. The finite-budget attaining laws are explicitly constructed via the conditional hypersimplex split; [RC165](../rc165/CONSTRUCTIVE_ATTAINMENT.md). Paired schedules give a separate sharp row-TV bound; operator diameter is not TV. Question: are the precise matched-marginal comparisons known in blocked/random-scan Gibbs or related extremal probability literature? [Paper 02](../PAPER_02_REVIEW_RC118.md).

## 3. Fixed reusable dictionary and an information jump

Four scores 0,1/3,2/3,1 with masses (1-4q,q,q,2q), 0<q<=1/5. Three independent public prices 1/6,1/2,2/3+d (0<d<=1/6), weights w_j>0 summing to one, w3*d<=min(w1,w2)/6. Choose one fixed inventory of at most two Boolean masks, then arbitrary finite adaptive trees and independent finite mixtures within it. Observable full trace and Bayes actions; no query fee. Label contrast masses (0,-q,-q,2q). Let B0=q*w3*d, B1=B0+q*w2/6, g=min(1/3+2d,2/3-2d)-d and B2=B1+q*w3*g. The exact minimum labelled-TV is 2q(w1+w2+2w3)-2B/d below B0; 2q(w2+w3)-12(B-B0) on [B0,B1]; 2q*w3-2(B-B1)/g on [B1,B2]; zero afterwards. The jump equals 2q*w1. Actual-unit IsLeast theorem RC166.exact_actual_frontier is certified, not only sampled. Allowing trial-specific independent inventory selection removes the discontinuity (RC169 analytical result). Question: is this exact constrained disclosure result known, or does the fixed reusable inventory give a substantive different model? [Paper 03](../PAPER_03_REVIEW_RC118.md).

These are mathematical review requests, not requests to endorse a general explanation of language evolution. Human studies are proposed, not conducted. 
