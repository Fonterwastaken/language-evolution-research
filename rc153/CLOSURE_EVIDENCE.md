# RC153 — fixed-scope closure evidence

This checkpoint does not add any theorem declarations. The denominator remains 397. At entry to the current work, RC151 had 329 positively audited main declarations. Exact RC151 build 49769492213, job 153325593011, subsequently passed individual audits for RC139CountLaw (5), RC122FullFrontier (14), RC141RawCatalogue (2), and RC145RawFeasible (4), bringing the positively audited total to 354. This consists of 263 earlier fully audited declarations and 91 later individually audited declarations, with 8 separate bridge declarations. Tree comparison confirms RC152 changed only the four as-yet-unverified modules and documentation, not the positively audited theorem files. The following modules account for all 43 remaining declarations:

| Module | Declarations | Status at RC152 |
|---|---:|---|
| RC140ImageMultiplier | 5 | Compiler fixes applied, new build required |
| RC147MajorityChannel | 14 | Compiler fixes applied, new build required |
| RC149SyndromeClosure | 13 | Dependent on RC140; not reached at RC151 |
| RC150DirectNormalization | 11 | Parser fix applied, new build required |

Static audit of the four files confirms all 43 names are present in Formal/Audit.lean, all are imported by Formal.lean, and none contains proof escape tokens outside comments. There are exactly 397 distinct main audit entries. This is not a kernel check. The RC153 proof edit expands the right-hand forward sum before distributing multiplication and division in RC149; this is a static correction, not a new compiler result.

## Claim-specific status

RC142 is closed **for the normalized finite-model IsLeast obligation** by actual compilation and axiom evidence, including arbitrary raw two-mask inventories with normalized depth-two trees. It does not independently cover the continuous history/seed model. RC141 raw-inventory equivalence is audited; arbitrary finite trees are still covered by candidate RC150. RC139 actual source-channel construction still requires compilation, and the zero-profile necessity and TV bridge remain to be mechanized. RC140 actual coset grouping still needs compilation, and finite-field basis identification remains separate. RC143 scope map is maintained, now correcting the obsolete RC119 status in the review manuscript. RC144 remains open until the exact final full build, all axiom checks and reproduction jobs pass.

The analytical necessity proof for Paper 01 has a short exact form: if every coordinate has posterior mean θ s(y) for a common sign s, then E[s(Y) Σ_i X_i]=nθ. Pointwise s(Y) Σ_i X_i ≤ |Σ_i X_i|. The majority moment identity gives E|Σ_i X_i|=Σ_i E[X_i M]=n c_n. For n≥1, θ≤c_n. This covers the zero-cut-profile obstruction for positive θ, since pairwise agreement almost surely implies a common sign for finitely many coordinates. For the actual channel, joint true-label mass differences are w(y)θ(s_i(y)-s_j(y))/2, and false-label differences have the opposite sign. Therefore labelled TV equals θ Σ_y w(y) 1{s_i(y)≠s_j(y)}. With output (v,b), w(v,b)=μ(v)/2, the indicator does not depend on b, yielding precisely the desired cut profile. These are analytical consequences, not newly certified declarations.

No claim of independent review, priority or empirical confirmation. No human data. 100% audit of existing declarations, when obtained, must not be interpreted as 100% formalization of every analytical extension.
