# RC171 — fixed 449-declaration evidence ledger

This is a dated evidence snapshot, not an assertion that the current aggregate build is green. The exact target is RC170 `027a1cd4e7b425dd0dfe1296929b648ebb5ff67c01b09fedac723ad6c02002c4`. No declarations or assumptions have been changed in this receipt.

- RC161: 397 main declarations and 8 separate RC101 bridges, full build and axiom checks, workflow 49775167951. All 48 baseline source modules are byte-identical to the target, as checked by Git blob IDs.
- RC168: individual module audit workflow 49777441175, job 153352995232, reported 172 post-RC117 declarations including all 38 extension declarations in RC156 (7), RC157 (5), RC159 (5), RC162 (13), RC163 (4), RC168 (4). These six extension source modules are unchanged at RC170. No missing or unapproved axioms in those modules.
- The only source module changed between RC168 and RC170 is RC166ActualUnits, whose 14 declarations await a new full compiler/axiom certificate. Thus 435/449 verified by exact source correspondence and 14 pending. The newest RC170 run 49778198334 is the decisive aggregate check; a pending run is not evidence of success.
- Source gate on RC170: 449 declarations, 55 modules, exact audit coverage. All four triggered reproduction suites passed, including SHA-256 manifest and exact enumeration. This is separate from Lean.

## Independent last-module mathematical check

In the finite four-scene model, actual prior weights are q(r,1,1,2), r=(1-4q)/q, and score x/3. At prices 1/6, 1/2, 2/3+d, the normalized positive and negative weighted margins are exactly the arrays in RC118Param. In the last price case the positive margins are (0,0,0,2/3-2d), negative margins (r(2/3+d),1/3+d,d,0). The inequalities determining all maxima hold for 0<=d<=1/6. The actual margins are q times these arrays. Full trace cells are subsets of the four scenes; taking sums, min, absolute values and nonnegative mixtures preserves this common positive scaling. Therefore R_actual=qR_normalized, V_actual=qV_normalized; R_actual<=B iff R_normalized<=B/q. This is the intended argument of actual_feasible_iff and exact_actual_frontier.

An additional exact-integer diagnostic was executed with seed 171, using independent path grouping versus recursive leaf partitions on randomized raw two-mask trees, including repeats and empty branches: 250 fixtures, 6,000 margin equalities, 3,651 tree comparisons, 250 finite mixtures, 14,490 empty leaves and 12,758 repeated query nodes. All passed. This is finite mathematical testing, not Lean certification. The frozen ledger records only compiler evidence as verified.

The 449-declaration target is frozen. No new theorem names, no relaxed hypotheses, no altered audit rules. A complete green build would certify the encoded statements, not automatically the full prose manuscripts, first priority or empirical linguistic claims.
