import Mathlib

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators
namespace RC101

-- A finite conditional-variance identity, for one coarse observation.
-- The full stochastic-channel construction is a separate manuscript argument.
theorem weighted_variance_identity {Y : Type*} [Fintype Y]
    (w f : Y → ℝ) (m : ℝ)
    (hw : ∑ y, w y = 1) (hm : ∑ y, w y * f y = m) :
    (∑ y, w y * (f y - m)^2) = (∑ y, w y * (f y)^2) - m^2 := by
  calc
    (∑ y, w y * (f y - m)^2) =
        ∑ y, (w y * (f y)^2 - (2*m)*(w y*f y) + m^2*w y) := by
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hm, hw]
      ring

theorem weighted_refinement_nondecreasing {Y : Type*} [Fintype Y]
    (w f : Y → ℝ) (m : ℝ) (hpos : ∀ y, 0 ≤ w y)
    (hw : ∑ y, w y = 1) (hm : ∑ y, w y * f y = m) :
    m^2 ≤ ∑ y, w y * (f y)^2 := by
  have h : 0 ≤ ∑ y, w y * (f y - m)^2 := by
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (hpos y) (sq_nonneg _)
  rw [weighted_variance_identity w f m hw hm] at h
  linarith

-- Arithmetic after the decision-tree reduction, not a certificate of that reduction.
theorem midpoint_low_fee (g : ℚ) (hg : g < 1/24) :
    min (1/72 : ℚ) (min (g/3) (1/36)) = g/3 := by
  have h₁ : g/3 ≤ (1/36 : ℚ) := by linarith
  have h₂ : g/3 ≤ (1/72 : ℚ) := by linarith
  rw [min_eq_left h₁, min_eq_right h₂]

theorem midpoint_high_fee (g : ℚ) (hg : 1/24 < g) :
    min (1/72 : ℚ) (min (g/3) (1/36)) = 1/72 := by
  apply min_eq_left
  apply le_min <;> linarith

theorem midpoint_boundary :
    min (1/72 : ℚ) (min ((1/24 : ℚ)/3) (1/36)) = 1/72 := by
  norm_num

theorem low_trace : ((3+2+3 : ℚ)/12) = 2/3 := by norm_num

theorem high_trace_gap (r : ℚ) (hr : r ≤ 1/2) :
    1/6 ≤ 2/3-r := by linarith

-- Rank reversal: erasure channel A and symmetric channel B.
theorem erasure_vs_bsc :
    (2/5 + (3/5)*(1/2) : ℚ) < 3/4 ∧
    (3/4 : ℚ)^2 + (1/4 : ℚ)^2 < 2/5 + (3/5)*(1/2) := by
  norm_num

end RC101

#print axioms RC101.weighted_variance_identity
#print axioms RC101.weighted_refinement_nondecreasing
#print axioms RC101.midpoint_low_fee
#print axioms RC101.midpoint_high_fee
#print axioms RC101.midpoint_boundary
#print axioms RC101.low_trace
#print axioms RC101.high_trace_gap
#print axioms RC101.erasure_vs_bsc
