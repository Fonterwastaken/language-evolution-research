import Mathlib

set_option autoImplicit false
open scoped BigOperators
namespace RC98

-- Posterior collision probability for one realized posterior vector.
theorem posterior_collision_bounds {H : Type*} [Fintype H] (p : H → ℝ)
    (m : H) (hp : ∀ j, 0 ≤ p j) (hn : ∑ j, p j = 1)
    (hm : ∀ j, p j ≤ p m) :
    p m*p m ≤ (∑ j, p j*p j) ∧ (∑ j, p j*p j) ≤ p m := by
  classical
  constructor
  · apply Finset.single_le_sum (f := fun j => p j*p j)
    · intro j _
      exact mul_nonneg (hp j) (hp j)
    · exact Finset.mem_univ m
  · calc
      (∑ j, p j*p j) ≤ ∑ j, p m*p j := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (hm j) (hp j)
      _ = p m := by rw [← Finset.mul_sum, hn, mul_one]

-- Finite weighted Jensen with the complete variance expansion.
theorem finite_jensen_square {Y : Type*} [Fintype Y] (w f : Y → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hn : ∑ y, w y = 1) :
    (∑ y, w y*f y)^2 ≤ ∑ y, w y*(f y)^2 := by
  let m := ∑ y, w y*f y
  have h : 0 ≤ ∑ y, w y*(f y-m)^2 := by
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (hw y) (sq_nonneg _)
  have he : (∑ y, w y*(f y-m)^2) = (∑ y, w y*(f y)^2)-m^2 := by
    calc
      (∑ y, w y*(f y-m)^2) = ∑ y, (w y*(f y)^2-2*m*(w y*f y)+m^2*w y) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn]
        change (∑ y, w y*(f y)^2)-2*m*m+m^2*1 = _
        ring
  rw [he] at h
  change m^2 ≤ _
  linarith

theorem acquisition_collision_bridge {H Y : Type*} [Fintype H] [Fintype Y]
    (w : Y → ℝ) (p : Y → H → ℝ) (m : Y → H)
    (hw : ∀ y, 0 ≤ w y) (hwn : ∑ y, w y = 1)
    (hp : ∀ y j, 0 ≤ p y j) (hpn : ∀ y, ∑ j, p y j = 1)
    (hm : ∀ y j, p y j ≤ p y (m y)) :
    (∑ y, w y*p y (m y))^2 ≤ (∑ y, w y*(∑ j, p y j*p y j)) ∧
    (∑ y, w y*(∑ j, p y j*p y j)) ≤ ∑ y, w y*p y (m y) := by
  constructor
  · apply le_trans (finite_jensen_square w (fun y => p y (m y)) hw hwn)
    apply Finset.sum_le_sum
    intro y _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (posterior_collision_bounds (p y) (m y) (hp y) (hpn y) (hm y)).1 (hw y)
  · apply Finset.sum_le_sum
    intro y _
    exact mul_le_mul_of_nonneg_left (posterior_collision_bounds (p y) (m y) (hp y) (hpn y) (hm y)).2 (hw y)

-- Symmetric-block chain: exact recovery after t generations, via the actual
-- one-dimensional recurrence for return probability in a lumped chain.
noncomputable def recovery (b α : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => α*recovery b α n + (1-α)/(b-1)*(1-recovery b α n)

theorem recovery_closed_form (b α : ℝ) (hb : 1 < b) (n : ℕ) :
    recovery b α n = 1/b+(1-1/b)*((b*α-1)/(b-1))^n := by
  have hb0 : b ≠ 0 := by linarith
  have hb1 : b-1 ≠ 0 := by linarith
  induction n with
  | zero => simp [recovery] <;> ring
  | succ n ih =>
    rw [recovery, ih, pow_succ]
    field_simp [hb0, hb1] <;> ring

end RC98
