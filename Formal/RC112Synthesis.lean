import Formal.RC110Submission
import Formal.WalshBasis
import Formal.Bridge

set_option autoImplicit false
open scoped BigOperators
namespace RC112

theorem posterior_sign_tv {Z : Type*} [Fintype Z] (w : Z → ℝ)
    (s t : Z → Bool) (θ : ℝ) (hw : ∀ z, 0 ≤ w z) (hθ : 0 ≤ θ) :
    (∑ z, |w z * ((if s z then θ else 0) - (if t z then θ else 0))|) =
      θ * (∑ z, if s z ≠ t z then w z else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  cases hs : s z <;> cases ht : t z <;>
    simp [hs, ht, abs_mul, abs_of_nonneg (hw z), abs_of_nonneg hθ, mul_comm]

theorem one_shot_four_bounds (p0 p1 p2 : ℝ)
    (h0 : 0 ≤ p0) (h1 : 0 ≤ p1) (h2 : 0 ≤ p2)
    (hn : p0+p1+p2=1) (hd : 3*p1+4*p2=3) :
    3/4 ≤ p1+p2 ∧ p1+p2 ≤ 1 := by
  constructor <;> linarith

theorem energy_sandwich {Z : Type*} [Fintype Z] (w f : Z → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hn : ∑ z, w z=1)
    (hf : ∀ z, |f z| ≤ 1) :
    (∑ z,w z*|f z|)^2 ≤ (∑ z,w z*(f z)^2) ∧
      (∑ z,w z*(f z)^2) ≤ ∑ z,w z*|f z| := by
  constructor
  · simpa only [sq_abs] using RC98.finite_jensen_square w (fun z => |f z|) hw hn
  · apply Finset.sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ (hw z)
    have h := mul_le_mul_of_nonneg_left (hf z) (abs_nonneg (f z))
    rw [mul_one, ← pow_two, sq_abs] at h
    exact h

theorem balanced_prevalence {X : Type*} [Fintype X] (p h : X → ℝ)
    (hn : ∑ x,p x=1) (hz : ∑ x,p x*h x=0) :
    (∑ x,p x*((1+h x)/2))=1/2 ∧ (∑ x,p x*((1-h x)/2))=1/2 := by
  constructor
  · calc
      _ = ∑ x, ((1/2 : ℝ)*p x+(1/2 : ℝ)*(p x*h x)) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn, hz]; ring
  · calc
      _ = ∑ x, ((1/2 : ℝ)*p x-(1/2 : ℝ)*(p x*h x)) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn, hz]; ring

theorem balanced_label_range (h : ℝ) (hh : |h| ≤ 1) :
    0 ≤ (1+h)/2 ∧ (1+h)/2 ≤ 1 ∧ 0 ≤ (1-h)/2 ∧ (1-h)/2 ≤ 1 := by
  have ha := abs_le.mp hh
  exact ⟨by linarith [ha.1], by linarith [ha.2], by linarith [ha.2], by linarith [ha.1]⟩

theorem prod_union_bound {J : Type*} (s : Finset J) (b : J → ℝ)
    (h0 : ∀ j,0 ≤ b j) (h1 : ∀ j,b j ≤ 1) :
    1 - (∑ j ∈ s, (1-b j)) ≤ ∏ j ∈ s,b j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : 0 ≤ ∑ j ∈ s,(1-b j) := by
      apply Finset.sum_nonneg
      intro j _
      exact sub_nonneg.mpr (h1 j)
    have hm := mul_le_mul_of_nonneg_left ih (h0 a)
    have hl := mul_nonneg (sub_nonneg.mpr (h1 a)) hs
    nlinarith only [hm, hl]

end RC112
