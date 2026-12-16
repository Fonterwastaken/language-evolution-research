import Formal.Frontier

set_option autoImplicit false
open scoped BigOperators
namespace RC108Decision

-- Secant upper bound for the payoff under arbitrary finite probability laws.
theorem secant_payoff (a b s t : ℝ) (hab : a < b) (hs : a ≤ s) (hs' : s ≤ b)
    (ht : a ≤ t) (ht' : t ≤ b) : max 0 (s-t) ≤ (s-a)*(b-t)/(b-a) := by
  have hba := sub_pos.mpr hab
  apply max_le
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht')) (le_of_lt hba)
  · apply (le_div_iff₀ hba).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ht)]

theorem jensen_gap_bound (a b m t : ℝ) (hab : a < b) (hm : a ≤ m) (hm' : m ≤ b)
    (ht : a ≤ t) (ht' : t ≤ b) : (m-a)*(b-t)/(b-a)-max 0 (m-t) ≤ (b-a)/4 := by
  have hba := sub_pos.mpr hab
  have h : (m-a)*(b-t)/(b-a)-max 0 (m-t) ≤ (t-a)*(b-t)/(b-a) := by
    by_cases hm2 : m ≤ t
    · rw [max_eq_left (sub_nonpos.mpr hm2),sub_zero]
      apply div_le_div_of_nonneg_right _ (le_of_lt hba)
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right hm2 a) (sub_nonneg.mpr ht')
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hm2))]
      have hn := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hm2)) (sub_nonneg.mpr ht)
      have he : (m-t) = (m-t)*(b-a)/(b-a) := by field_simp [ne_of_gt hba]
      conv_lhs => rw [he]
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hba)
      nlinarith only [hn]
  apply le_trans h
  apply (div_le_iff₀ hba).mpr
  nlinarith only [sq_nonneg (2*t-a-b)]

-- This is the actual full-information value bound for a finite conditional law,
-- not a statement assuming the Jensen-gap bound as a hypothesis.
theorem full_information_value {X : Type*} [Fintype X] (p s : X → ℝ) (a b t : ℝ)
    (hab : a < b) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x=1)
    (hs : ∀ x, a ≤ s x) (hs' : ∀ x, s x ≤ b) (ht : a ≤ t) (ht' : t ≤ b) :
    (∑ x, p x*max 0 (s x-t))-max 0 ((∑ x, p x*s x)-t) ≤ (b-a)/4 := by
  let m := ∑ x, p x*s x
  have hma : a ≤ m := by
    calc
      a = ∑ x, p x*a := by rw [← Finset.sum_mul,hp1,one_mul]
      _ ≤ m := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hs x) (hp x))
  have hmb : m ≤ b := by
    calc
      m ≤ ∑ x, p x*b := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hs' x) (hp x))
      _ = b := by rw [← Finset.sum_mul,hp1,one_mul]
  have he : (∑ x, p x*max 0 (s x-t)) ≤ (m-a)*(b-t)/(b-a) := by
    calc
      _ ≤ ∑ x, p x*((s x-a)*(b-t)/(b-a)) := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (secant_payoff a b (s x) t hab (hs x) (hs' x) ht ht') (hp x))
      _ = ∑ x, (p x*s x-p x*a)*((b-t)/(b-a)) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.sum_mul,hp1,one_mul]; change (m-a)*((b-t)/(b-a)) = _; ring
  change (∑ x, p x*max 0 (s x-t))-max 0 (m-t) ≤ (b-a)/4
  exact le_trans (sub_le_sub_right he _) (jensen_gap_bound a b m t hab hma hmb ht ht')

end RC108Decision
