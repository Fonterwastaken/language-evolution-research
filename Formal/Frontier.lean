import Formal.Architecture
import Formal.Horizon

set_option autoImplicit false
open scoped BigOperators
namespace RC108

noncomputable def contrast {X : Type*} [Fintype X] (p h q : X → ℝ) : ℝ := ∑ x, p x*h x*q x
noncomputable def tvAction (T d : ℝ) : ℝ := |d|+|T-d|

-- Sharp pointwise lower floor, attained on the closed interval between 0 and T.
theorem action_floor (T d : ℝ) : |T| ≤ tvAction T d := by
  have h := abs_add_le d (T-d)
  unfold tvAction
  have he : d+(T-d)=T := by ring
  rw [he] at h
  exact h

theorem action_lipschitz (T a b : ℝ) : tvAction T a - tvAction T b ≤ 2*|a-b| := by
  have h1 := abs_add_le (a-b) b
  have h2 := abs_add_le (b-a) (T-b)
  have he : a-b+b = a := by ring
  have hf : b-a+(T-b) = T-a := by ring
  rw [he] at h1
  rw [hf,abs_sub_comm b a] at h2
  unfold tvAction
  linarith

-- The contrast change is bounded by the probability of a disagreement of actions.
theorem contrast_stability {X : Type*} [Fintype X] (p h q a : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hh : ∀ x, |h x| ≤ 1) :
    |contrast p h q-contrast p h a| ≤ ∑ x, p x*|q x-a x| := by
  classical
  have he : contrast p h q-contrast p h a = ∑ x, p x*h x*(q x-a x) := by
    simp only [contrast,mul_sub,Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ x, |p x*h x*(q x-a x)| := by
      exact RC102.abs_finite_sum_le Finset.univ (fun x => p x*h x*(q x-a x))
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul,abs_mul,abs_of_nonneg (hp x)]
      have hn := mul_le_mul_of_nonneg_left (hh x) (hp x)
      simpa only [mul_one] using mul_le_mul_of_nonneg_right hn (abs_nonneg (q x-a x))

-- Uniform decision margin gives the general information/regret bound, for any real h in [-1,1].
theorem price_regret_bound {X : Type*} [Fintype X] (p h q a c : X → ℝ) (T δ : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hh : ∀ x, |h x| ≤ 1) (hδ : 0 < δ) (hc : ∀ x, δ ≤ c x) :
    tvAction T (contrast p h a) - tvAction T (contrast p h q) ≤
      2*(∑ x, p x*c x*|q x-a x|)/δ := by
  have h1 := action_lipschitz T (contrast p h a) (contrast p h q)
  rw [abs_sub_comm] at h1
  have h2 := contrast_stability p h q a hp hh
  have h3 : δ*(∑ x, p x*|q x-a x|) ≤ ∑ x, p x*c x*|q x-a x| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have he := mul_le_mul_of_nonneg_left (hc x) (hp x)
    have hf := mul_le_mul_of_nonneg_right he (abs_nonneg (q x-a x))
    nlinarith only [hf]
  have h4 : (∑ x, p x*|q x-a x|) ≤ (∑ x, p x*c x*|q x-a x|)/δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa only [mul_comm δ] using h3
  rw [mul_div_assoc]
  linarith only [h1,h2,h4]

-- A universal fractional-knapsack dual certificate. This applies to every finite scene/price count.
theorem knapsack_dual {I : Type*} [Fintype I] (c cap x : I → ℝ) (B lam : ℝ)
    (hlam : 0 ≤ lam) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ cap i) (hB : (∑ i, c i*x i) ≤ B) :
    (∑ i, x i) ≤ lam*B + ∑ i, cap i*max 0 (1-lam*c i) := by
  have hp (i : I) : x i ≤ lam*(c i*x i)+cap i*max 0 (1-lam*c i) := by
    by_cases h : 0 ≤ 1-lam*c i
    · rw [max_eq_right h]
      have h1 := mul_le_mul_of_nonneg_right (hx i).2 h
      nlinarith only [h1]
    · have h1 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hx i).1
      rw [max_eq_left (le_of_not_ge h),mul_zero,add_zero]
      nlinarith only [h1]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hp i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have hb := mul_le_mul_of_nonneg_left hB hlam
  linarith

-- Threshold saturation produces equality, hence an optimal exact certificate.
theorem knapsack_threshold_optimal {I : Type*} [Fintype I] (c cap x y : I → ℝ) (B lam : ℝ)
    (hlam : 0 ≤ lam) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ cap i) (hB : (∑ i, c i*y i) ≤ B)
    (hcost : (∑ i, c i*x i) = B)
    (hfill : ∀ i, 0 < 1-lam*c i → x i=cap i)
    (hzero : ∀ i, 1-lam*c i < 0 → x i=0) : (∑ i, y i) ≤ ∑ i, x i := by
  have h := knapsack_dual c cap y B lam hlam hy hB
  have he (i : I) : x i = lam*(c i*x i)+cap i*max 0 (1-lam*c i) := by
    rcases lt_trichotomy (1-lam*c i) 0 with hn|hz|hp
    · rw [hzero i hn,max_eq_left (le_of_lt hn)]
      ring
    · rw [max_eq_left (le_of_eq hz),mul_zero,add_zero]
      nlinarith only [congrArg (fun r : ℝ => r*x i) hz]
    · rw [hfill i hp,max_eq_right (le_of_lt hp)]
      ring
  have hs : (∑ i, x i) = lam*B + ∑ i, cap i*max 0 (1-lam*c i) := by
    calc
      _ = ∑ i, (lam*(c i*x i)+cap i*max 0 (1-lam*c i)) := Finset.sum_congr rfl (fun i _ => he i)
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hcost]
  linarith

-- Generic product testing lower bound, valid at every horizon and skew prior.
theorem overlap_lower {X : Type*} [Fintype X] (P Q : X → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) (n : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min u v*(∑ x, min (P x) (Q x))^n ≤ RC104.overlap P Q n u v := by
  have hn : 0 ≤ ∑ x, min (P x) (Q x) := Finset.sum_nonneg (fun x _ => le_min (hP x) (hQ x))
  induction n generalizing u v with
  | zero => simp [RC104.overlap]
  | succ n ih =>
    simp only [RC104.overlap,pow_succ]
    calc
      _ = ∑ x, (min u v*min (P x) (Q x))*(∑ x, min (P x) (Q x))^n := by
        rw [← Finset.sum_mul,← Finset.mul_sum]
        ring
      _ ≤ ∑ x, min (u*P x) (v*Q x)*(∑ x, min (P x) (Q x))^n := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hn _)
        apply le_min
        · exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (hP x) (hQ x)) hu
        · exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min (hP x) (hQ x)) hv
      _ ≤ _ := Finset.sum_le_sum (fun x _ => ih _ _ (mul_nonneg hu (hP x)) (mul_nonneg hv (hQ x)))

end RC108
