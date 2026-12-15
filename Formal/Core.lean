import Mathlib

set_option autoImplicit false
namespace LinguisticsRC97

-- Algebraic core of P2-97B. The stochastic reduction to this formula is separate.
theorem drift_identity (a L s : ℝ) (ha : 0 < a) (hL : 0 < L) (hs : 0 < s) :
    let t := a / (a + 1)
    let e := 1 / (L + 1)
    let p := a * s / (a * s + 1)
    let q := a / (a + s)
    let u := (1-e)*p + e*q
    let v := e*p + (1-e)*q
    v-t+t*(u-v) = a*(a-1)*(s-1)*(L-s)/((L+1)*(a+1)*(a+s)*(a*s+1)) := by
  dsimp
  have h1 : a + 1 ≠ 0 := by positivity
  have h2 : L + 1 ≠ 0 := by positivity
  have h3 : a * s + 1 ≠ 0 := by positivity
  have h4 : a + s ≠ 0 := by positivity
  field_simp [h1,h2,h3,h4] <;> ring

-- Exact stationary mass in a non-symmetric powered-posterior counterexample.
theorem asymmetric_example :
    let u : ℚ := (1/16)*(4/53)+(15/16)*(100/109)
    let v : ℚ := (7/16)*(4/53)+(9/16)*(100/109)
    v/(1-u+v) = 3172/3953 ∧ v/(1-u+v) > 4/5 := by
  norm_num

-- P2-97A: abstract pointwise MAP criterion (not the Markov-chain proof).
theorem map_threshold {Y : Type*} (R Λ : ℝ) (ratio : Y → ℝ)
    (hmax : ∀ y, ratio y ≤ Λ) (hatt : ∃ y, ratio y = Λ) :
    (∀ y, ratio y < R) ↔ Λ < R := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := hatt
    simpa [hy] using h y
  · intro h y
    exact lt_of_le_of_lt (hmax y) h

-- P3-97: core pointwise clipping inequality, before integration.
theorem clipping_bound (r h c : ℝ) (hr : 0 ≤ r) (hh : 0 < h)
    (hrh : r ≤ h) (hc : 0 ≤ c) (hch : c ≤ h) :
    r * c / h ≤ min r c := by
  apply le_min
  · apply (div_le_iff₀ hh).2
    exact mul_le_mul_of_nonneg_left hch hr
  · apply (div_le_iff₀ hh).2
    calc
      r*c ≤ h*c := mul_le_mul_of_nonneg_right hrh hc
      _ = c*h := mul_comm _ _

-- P3-97: harmonic-mean identity at the design crossing.
theorem harmonic_crossing (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (2*x*y/(x+y))/2*(1/x+1/y) = 1 := by
  have h1 : x ≠ 0 := ne_of_gt hx
  have h2 : y ≠ 0 := ne_of_gt hy
  have h3 : x+y ≠ 0 := by positivity
  field_simp [h1,h2,h3] <;> ring

-- P1-97: a nonnegative remainder gives the zero-information-event lower bound.
theorem pair_error_lower (p remainder : ℝ) (h : 0 ≤ remainder) :
    p/2 ≤ p/2 + remainder := by linarith

#print axioms drift_identity
#print axioms asymmetric_example
#print axioms map_threshold
#print axioms clipping_bound
#print axioms harmonic_crossing
#print axioms pair_error_lower
end LinguisticsRC97
