import Formal.Core

set_option autoImplicit false
open scoped BigOperators
namespace RC98

-- All-price-law strict boundary bound, conditional on the truncation gap
-- and a boundary-optimal policy with H paid lookups in expectation.
theorem boundary_fee_bound (B G δ H M loss R : ℝ)
    (hδ : 0 < δ) (hH : 0 ≤ H) (hM : H ≤ M)
    (htrunc : R+δ ≤ loss+B*H) (hopt : loss+G*H = R) :
    0 < H ∧ G < B ∧ 0 < M ∧ G ≤ B-δ/M := by
  have hgap : δ ≤ (B-G)*H := by nlinarith only [htrunc, hopt]
  have hp : 0 < H := by
    by_contra! hn
    have hz : H = 0 := le_antisymm hn hH
    rw [hz, mul_zero] at hgap
    linarith
  have hb : G < B := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hH
    linarith
  have hm : 0 < M := lt_of_lt_of_le hp hM
  have hupper := mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr (le_of_lt hb))
  have hf : δ/M ≤ B-G := (div_le_iff₀ hm).2 (le_trans hgap hupper)
  exact ⟨hp, hb, hm, by linarith⟩

theorem boundary_reads_lower (B G δ H : ℝ) (h : G < B) (hgap : δ ≤ (B-G)*H) :
    δ/(B-G) ≤ H := by
  apply (div_le_iff₀ (sub_pos.mpr h)).2
  simpa only [mul_comm H (B-G)] using hgap

-- Quantitative architecture gap above threshold (Paper 03 Theorem 3).
theorem architecture_high_fee_gap (B G γ δ H loss R : ℝ)
    (hBG : G < B) (hGγ : G < γ) (hγB : γ < B)
    (htrunc : R+δ ≤ loss+B*H) (hfront : R ≤ loss+G*H) :
    δ*(γ-G)/(B-G) ≤ loss+γ*H-R := by
  have hp : 0 < B-G := sub_pos.mpr hBG
  have ha : δ-(B-γ)*H ≤ loss+γ*H-R := by nlinarith only [htrunc]
  have hb : (γ-G)*H ≤ loss+γ*H-R := by nlinarith only [hfront]
  have hc := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (le_of_lt hGγ))
  have hd := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (le_of_lt hγB))
  apply (div_le_iff₀ hp).2
  nlinarith only [hc, hd]

theorem one_read_gap (a B D v : ℝ) (ha : 0 < a) (hB : 0 ≤ B)
    (hD : 0 < D) : a*D/(a+B) ≤ max (a*v) (D-B*v) := by
  have hd : 0 < a+B := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (a*v) (D-B*v)) hB
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right (a*v) (D-B*v)) (le_of_lt ha)
  apply (div_le_iff₀ hd).2
  nlinarith only [h₁, h₂]

-- Four-scene result: the integrated clipping inequality, over a genuinely
-- specified finite price distribution rather than just one price.
noncomputable def tentMean {T : Type*} [Fintype T] (w r : T → ℝ) : ℝ := ∑ t, w t*r t

theorem integrated_clipping {T : Type*} [Fintype T] (w r : T → ℝ) (h c : ℝ)
    (hh : 0 < h) (hc : 0 ≤ c) (hch : c ≤ h)
    (hw : ∀ t, 0 ≤ w t) (hr : ∀ t, 0 ≤ r t) (hrh : ∀ t, r t ≤ h) :
    tentMean w r*c/h ≤ tentMean w (fun t => min (r t) c) := by
  unfold tentMean
  calc
    (∑ t, w t*r t)*c/h = ∑ t, w t*(r t*c/h) := by
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [div_eq_mul_inv]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_left (LinguisticsRC97.clipping_bound (r t) h c (hr t) hh (hrh t) hc hch) (hw t)

noncomputable def criticalFee (x y : ℝ) : ℝ := 2*x*y/(x+y)

theorem critical_half_bounds (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 < criticalFee x y/2 ∧ criticalFee x y/2 < x ∧ criticalFee x y/2 < y := by
  have hxy : 0 < x+y := by linarith
  have h : criticalFee x y/2 = x*y/(x+y) := by unfold criticalFee; ring
  rw [h]
  refine ⟨div_pos (mul_pos hx hy) hxy, ?_, ?_⟩
  · apply (div_lt_iff₀ hxy).2
    nlinarith only [mul_pos hx hx]
  · apply (div_lt_iff₀ hxy).2
    nlinarith only [mul_pos hy hy]

theorem harmonic_fee_upper {T : Type*} [Fintype T] (w r₀ r₂ : T → ℝ)
    (x y D : ℝ) (hx : 0 < x) (hy : 0 < y) (hw : ∀ t, 0 ≤ w t)
    (hr₀ : ∀ t, 0 ≤ r₀ t) (hr₂ : ∀ t, 0 ≤ r₂ t)
    (hb₀ : ∀ t, r₀ t ≤ x) (hb₂ : ∀ t, r₂ t ≤ y)
    (hD₀ : D ≤ tentMean w r₀) (hD₂ : D ≤ tentMean w r₂) :
    D ≤ tentMean w (fun t => min (r₀ t) (criticalFee x y/2)) +
        tentMean w (fun t => min (r₂ t) (criticalFee x y/2)) := by
  let c := criticalFee x y/2
  have hc := critical_half_bounds x y hx hy
  have h₀ := integrated_clipping w r₀ x c hx (le_of_lt hc.1) (le_of_lt hc.2.1) hw hr₀ hb₀
  have h₂ := integrated_clipping w r₂ y c hy (le_of_lt hc.1) (le_of_lt hc.2.2) hw hr₂ hb₂
  have ha := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD₀ (le_of_lt hc.1)) (le_of_lt hx)
  have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD₂ (le_of_lt hc.1)) (le_of_lt hy)
  have hsum : D*c/x+D*c/y = D := by
    have hcross := LinguisticsRC97.harmonic_crossing x y hx hy
    change c*(1/x+1/y) = 1 at hcross
    calc
      D*c/x+D*c/y = D*(c*(1/x+1/y)) := by ring
      _ = D := by rw [hcross, mul_one]
  change D ≤ tentMean w (fun t => min (r₀ t) c) + tentMean w (fun t => min (r₂ t) c)
  linarith only [h₀, h₂, ha, hb, hsum]

-- Sharpness at the midpoint design: all three integrated tent heights
-- equal k; both outer tents are clipped at the proposed critical fee.
theorem midpoint_crossing (x y k : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (k/x)*min x (criticalFee x y/2) + (k/y)*min y (criticalFee x y/2) = k := by
  have hc := critical_half_bounds x y hx hy
  rw [min_eq_right (le_of_lt hc.2.1), min_eq_right (le_of_lt hc.2.2)]
  have hcross := LinguisticsRC97.harmonic_crossing x y hx hy
  change (criticalFee x y/2)*(1/x+1/y) = 1 at hcross
  calc
    k/x*(criticalFee x y/2)+k/y*(criticalFee x y/2) = k*((criticalFee x y/2)*(1/x+1/y)) := by ring
    _ = k := by rw [hcross, mul_one]

theorem harmonic_geometry_bound (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    criticalFee x y ≤ (x+y)/2 := by
  unfold criticalFee
  apply (div_le_iff₀ (show 0 < x+y by linarith)).2
  nlinarith only [sq_nonneg (x-y)]

end RC98
