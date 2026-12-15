import Formal.Core

set_option autoImplicit false
open scoped BigOperators
namespace RC98

-- Actual binary-class stationarity, rather than a stipulated drift sign.
noncomputable def binaryStationary (u v : ℝ) : ℝ := v/(1-u+v)

theorem binary_stationarity_iff (u v p : ℝ) (h : 0 < 1-u+v) :
    p = p*u+(1-p)*v ↔ p = binaryStationary u v := by
  unfold binaryStationary
  constructor
  · intro hp
    apply (eq_div_iff (ne_of_gt h)).2
    nlinarith only [hp]
  · intro hp
    have hh := (eq_div_iff (ne_of_gt h)).1 hp
    nlinarith only [hh]

theorem binaryStationary_range (u v : ℝ) (hu : u ≤ 1) (hv : 0 ≤ v)
    (h : 0 < 1-u+v) : 0 ≤ binaryStationary u v ∧ binaryStationary u v ≤ 1 := by
  unfold binaryStationary
  exact ⟨div_nonneg hv (le_of_lt h), (div_le_iff₀ h).2 (by linarith)⟩

theorem binary_stationary_gap (u v t : ℝ) (h : 0 < 1-u+v) :
    binaryStationary u v - t = (v-t+t*(u-v))/(1-u+v) := by
  unfold binaryStationary
  field_simp [ne_of_gt h] <;> ring

noncomputable def orbitU (a L s : ℝ) : ℝ := (1-1/(L+1))*(a*s/(a*s+1)) + (1/(L+1))*(a/(a+s))
noncomputable def orbitV (a L s : ℝ) : ℝ := (1/(L+1))*(a*s/(a*s+1)) + (1-1/(L+1))*(a/(a+s))

theorem orbit_gap (a L s : ℝ) (ha : 1 < a) (hL : 1 < L) (hs : 1 < s)
    (hden : 0 < 1-orbitU a L s+orbitV a L s) :
    binaryStationary (orbitU a L s) (orbitV a L s) - a/(a+1) =
      (a*(a-1)*(s-1)*(L-s)/((L+1)*(a+1)*(a+s)*(a*s+1)))/(1-orbitU a L s+orbitV a L s) := by
  rw [binary_stationary_gap _ _ _ hden]
  have hd := LinguisticsRC97.drift_identity a L s (by linarith) (by linarith) (by linarith)
  change orbitV a L s - a/(a+1) + a/(a+1)*(orbitU a L s-orbitV a L s) = _ at hd
  rw [hd]

theorem orbit_sign (a L s : ℝ) (ha : 1 < a) (hL : 1 < L) (hs : 1 < s)
    (hden : 0 < 1-orbitU a L s+orbitV a L s) :
    (a/(a+1) < binaryStationary (orbitU a L s) (orbitV a L s) ↔ s < L) ∧
    (binaryStationary (orbitU a L s) (orbitV a L s) < a/(a+1) ↔ L < s) := by
  have hgap := orbit_gap a L s ha hL hs hden
  have hap : 0 < a := by linarith
  have hLp : 0 < L := by linarith
  have hsp : 0 < s := by linarith
  have hcoef : 0 < a*(a-1)*(s-1) := mul_pos (mul_pos hap (sub_pos.mpr ha)) (sub_pos.mpr hs)
  have hd : 0 < (L+1)*(a+1)*(a+s)*(a*s+1) := by positivity
  constructor
  · constructor
    · intro h
      have hh : 0 < binaryStationary (orbitU a L s) (orbitV a L s)-a/(a+1) := sub_pos.mpr h
      rw [hgap] at hh
      by_contra! hn
      have hn' := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hcoef) (sub_nonpos.mpr hn)
      have hh' := div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hn' (le_of_lt hd)) (le_of_lt hden)
      linarith
    · intro h
      have hh := div_pos (div_pos (mul_pos hcoef (sub_pos.mpr h)) hd) hden
      rw [← hgap] at hh
      exact sub_pos.mp hh
  · constructor
    · intro h
      have hh : binaryStationary (orbitU a L s) (orbitV a L s)-a/(a+1) < 0 := sub_neg.mpr h
      rw [hgap] at hh
      by_contra! hn
      have hn' := mul_nonneg (le_of_lt hcoef) (sub_nonneg.mpr hn)
      have hh' := div_nonneg (div_nonneg hn' (le_of_lt hd)) (le_of_lt hden)
      linarith
    · intro h
      have hh := div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcoef (sub_neg.mpr h)) hd) hden
      rw [← hgap] at hh
      exact sub_neg.mp hh

-- Exact MAP set criterion: both within-class maxima are actually attained.
noncomputable def MAPmax {H : Type*} (w : H → ℝ) (h : H) : Prop := ∀ j, w j ≤ w h

theorem all_maximizers_regular {H : Type*} (C : H → Prop) (w : H → ℝ)
    (mC mI : ℝ) (hc : ∀ h, C h → w h ≤ mC)
    (hi : ∀ h, ¬ C h → w h ≤ mI)
    (ac : ∃ h, C h ∧ w h = mC) (ai : ∃ h, ¬ C h ∧ w h = mI) :
    (∀ h, MAPmax w h → C h) ↔ mI < mC := by
  classical
  obtain ⟨c, hC, hc_eq⟩ := ac
  obtain ⟨i, hI, hi_eq⟩ := ai
  constructor
  · intro h
    by_contra! hn
    have hm : MAPmax w i := by
      intro j
      rw [hi_eq]
      by_cases hj : C j
      · exact le_trans (hc j hj) hn
      · exact hi j hj
    exact hI (h i hm)
  · intro h j hj
    by_contra hn
    have hh := hj c
    rw [hc_eq] at hh
    exact (not_le_of_gt h) (le_trans hh (hi j hn))

-- Finite positive-reach support theorem: if some teacher can output j,
-- and that output is possible from every teacher, stationary j is positive.
noncomputable def Stationary {H : Type*} [Fintype H] (K : H → H → ℝ) (p : H → ℝ) : Prop :=
  ∀ j, p j = ∑ i, p i*K i j

theorem stationary_support {H : Type*} [Fintype H] (K : H → H → ℝ) (p : H → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hK : ∀ i j, 0 ≤ K i j)
    (hpos : ∃ i, 0 < p i) (hstat : Stationary K p)
    (hreach : ∀ i j, (∃ k, 0 < K k j) → 0 < K i j) (j : H) :
    0 < p j ↔ ∃ k, 0 < K k j := by
  classical
  constructor
  · intro hj
    by_contra! hn
    have hz : ∀ i, K i j = 0 := fun i => le_antisymm (hn i) (hK i j)
    have hzero := hstat j
    simp [hz] at hzero
    linarith
  · intro hj
    obtain ⟨i, hi⟩ := hpos
    have hs : p i*K i j ≤ ∑ k, p k*K k j := by
      apply Finset.single_le_sum (f := fun k => p k*K k j)
      · intro k _
        exact mul_nonneg (hp k) (hK k j)
      · exact Finset.mem_univ i
    rw [← hstat j] at hs
    exact lt_of_lt_of_le (mul_pos hi (hreach i j hj)) hs

-- Positivity of each output column follows from a full-support teacher
-- channel and a nonnegative learner; no irreducibility hypothesis hidden.
noncomputable def composedKernel {H Y : Type*} [Fintype Y]
    (L : H → Y → ℝ) (T : Y → H → ℝ) (i j : H) : ℝ := ∑ y, L i y*T y j

theorem composed_reach {H Y : Type*} [Fintype Y]
    (L : H → Y → ℝ) (T : Y → H → ℝ)
    (hL : ∀ i y, 0 < L i y) (hT : ∀ y j, 0 ≤ T y j) (i j : H) :
    0 < composedKernel L T i j ↔ ∃ y, 0 < T y j := by
  classical
  unfold composedKernel
  constructor
  · intro h
    by_contra! hn
    have hz : ∀ y, T y j = 0 := fun y => le_antisymm (hn y) (hT y j)
    simp [hz] at h
  · rintro ⟨y, hy⟩
    have hs : L i y*T y j ≤ ∑ z, L i z*T z j := by
      apply Finset.single_le_sum (f := fun z => L i z*T z j)
      · intro z _
        exact mul_nonneg (le_of_lt (hL i z)) (hT z j)
      · exact Finset.mem_univ y
    exact lt_of_lt_of_le (mul_pos (hL i y) hy) hs

-- Stationary flow bound for a class (the aggregate balance is explicit).
theorem stationary_flow_bound (p η outflow inflow : ℝ)
    (hη : 0 ≤ η) (hout : p*η ≤ outflow) (hin : inflow ≤ 1-p)
    (hbal : outflow = inflow) : p ≤ 1/(1+η) := by
  apply (le_div_iff₀ (show 0 < 1+η by linarith)).2
  nlinarith only [hout, hin, hbal]

-- A posterior-sampling transition has the specified prior as stationary law
-- when the joint law is expressed by the two conditional factorizations.
theorem posterior_stationary {H Y : Type*} [Fintype H] [Fintype Y]
    (prior : H → ℝ) (evidence : Y → ℝ) (L : H → Y → ℝ) (T : Y → H → ℝ)
    (hjoint : ∀ i y, prior i*L i y = evidence y*T y i)
    (hT : ∀ y, ∑ i, T y i = 1) (hL : ∀ i, ∑ y, L i y = 1) :
    Stationary (composedKernel L T) prior := by
  classical
  intro j
  symm
  calc
    (∑ i, prior i*composedKernel L T i j) = ∑ i, ∑ y, (prior i*L i y)*T y j := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [composedKernel, Finset.mul_sum, mul_assoc]
    _ = ∑ y, ∑ i, (prior i*L i y)*T y j := Finset.sum_comm
    _ = ∑ y, ∑ i, (evidence y*T y i)*T y j := by
      simp only [hjoint]
    _ = ∑ y, evidence y*T y j := by
      apply Finset.sum_congr rfl
      intro y _
      calc
        (∑ i, (evidence y*T y i)*T y j) = ∑ i, (evidence y*T y j)*T y i := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = evidence y*T y j := by rw [← Finset.mul_sum, hT, mul_one]
    _ = ∑ y, prior j*L j y := by simp only [← hjoint]
    _ = prior j := by rw [← Finset.mul_sum, hL, mul_one]

-- The finite-channel MAP threshold itself for every stationary law.
-- hselect encodes positive probability for every tied maximizer.
theorem stationary_MAP_threshold {H Y : Type*} [Fintype H] [Fintype Y]
    (C : H → Prop) [DecidablePred C] (L : H → Y → ℝ) (T : Y → H → ℝ) (p : H → ℝ)
    (R Λ : ℝ) (MC MI : Y → ℝ)
    (hL : ∀ i y, 0 < L i y) (hT : ∀ y i, 0 ≤ T y i)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hstat : Stationary (composedKernel L T) p)
    (hMC : ∀ y, 0 < MC y)
    (hc : ∀ y i, C i → L i y ≤ MC y)
    (hi : ∀ y i, ¬ C i → L i y ≤ MI y)
    (ac : ∀ y, ∃ i, C i ∧ L i y = MC y)
    (ai : ∀ y, ∃ i, ¬ C i ∧ L i y = MI y)
    (hR : 0 < R) (hmax : ∀ y, MI y/MC y ≤ Λ)
    (hatt : ∃ y, MI y/MC y = Λ)
    (hselect : ∀ y i, 0 < T y i ↔
      MAPmax (fun j => if C j then R*L j y else L j y) i) :
    (∀ i, ¬ C i → p i = 0) ↔ Λ < R := by
  classical
  have hpos : ∃ i, 0 < p i := by
    by_contra! h
    have hz : ∀ i, p i = 0 := fun i => le_antisymm (h i) (hp i)
    norm_num [hz] at hp1
  have hK : ∀ i j, 0 ≤ composedKernel L T i j := by
    intro i j
    unfold composedKernel
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (le_of_lt (hL i y)) (hT y j)
  have hreach : ∀ i j, (∃ k, 0 < composedKernel L T k j) →
      0 < composedKernel L T i j := by
    rintro i j ⟨k, hk⟩
    exact (composed_reach L T hL hT i j).2 ((composed_reach L T hL hT k j).1 hk)
  have hsupport : ∀ j, 0 < p j ↔ ∃ y, 0 < T y j := by
    intro j
    rw [stationary_support (composedKernel L T) p hp hK hpos hstat hreach j]
    constructor
    · rintro ⟨i, hi⟩
      exact (composed_reach L T hL hT i j).1 hi
    · intro h
      obtain ⟨i, _⟩ := hpos
      exact ⟨i, (composed_reach L T hL hT i j).2 h⟩
  have hmap : ∀ y, (∀ i, 0 < T y i → C i) ↔ MI y/MC y < R := by
    intro y
    have hcc : ∀ i, C i → (if C i then R*L i y else L i y) ≤ R*MC y := by
      intro i h
      simp only [if_pos h]
      exact mul_le_mul_of_nonneg_left (hc y i h) (le_of_lt hR)
    have hii : ∀ i, ¬ C i → (if C i then R*L i y else L i y) ≤ MI y := by
      intro i h
      simpa only [if_neg h] using hi y i h
    have hac : ∃ i, C i ∧ (if C i then R*L i y else L i y) = R*MC y := by
      obtain ⟨i, h, he⟩ := ac y
      exact ⟨i, h, by simp [h, he]⟩
    have hai : ∃ i, ¬ C i ∧ (if C i then R*L i y else L i y) = MI y := by
      obtain ⟨i, h, he⟩ := ai y
      exact ⟨i, h, by simp [h, he]⟩
    rw [div_lt_iff₀ (hMC y)]
    simpa only [hselect] using all_maximizers_regular C
      (fun i => if C i then R*L i y else L i y) (R*MC y) (MI y) hcc hii hac hai
  have hthreshold : (∀ y : Y, MI y / MC y < R) ↔ Λ < R :=
    LinguisticsRC97.map_threshold (Y := Y) R Λ (fun y : Y => MI y / MC y) hmax hatt
  rw [← hthreshold]
  constructor
  · intro h y
    apply (hmap y).1
    intro i ht
    by_contra hn
    have hpi := (hsupport i).2 ⟨y, ht⟩
    rw [h i hn] at hpi
    exact (lt_irrefl 0) hpi
  · intro h i hiC
    by_contra hn
    have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hn)
    obtain ⟨y, hy⟩ := (hsupport i).1 hpi
    exact hiC ((hmap y).2 (h y) i hy)

-- If every positively weighted orbit favors a common drift direction,
-- at least one strictly favorable orbit makes the combined drift strict.
theorem weighted_drift_positive {Y : Type*} [Fintype Y] (w D : Y → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hD : ∀ y, 0 ≤ D y)
    (hstrict : ∃ y, 0 < w y ∧ 0 < D y) : 0 < ∑ y, w y*D y := by
  classical
  obtain ⟨y, hy, hd⟩ := hstrict
  have hsum : w y*D y ≤ ∑ z, w z*D z := by
    apply Finset.single_le_sum (f := fun z => w z*D z)
    · intro z _
      exact mul_nonneg (hw z) (hD z)
    · exact Finset.mem_univ y
  exact lt_of_lt_of_le (mul_pos hy hd) hsum

end RC98
