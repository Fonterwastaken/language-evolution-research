import Formal.RC122Posterior

set_option autoImplicit false
open scoped BigOperators
namespace RC124
open RC122Posterior

-- Quotient-free spectral identity, valid also for rank-deficient maps:
-- card(G)*lambda equals the observation-weighted product of two
-- conditional character numerators divided by the Bayes normalizer.
theorem posterior_character_energy {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] (A : G →+ H) (w : H → ℝ)
    (χ : G → ℂ) (hm : ∀ a b,χ (a+b)=χ a*χ b) (hunit : ∀ x,χ (-x)*χ x=1) :
    (Fintype.card G:ℂ)*(∑ v,(kernel A w 0 v:ℂ)*χ v) =
      ∑ y, ((∑ x,(w (y-A x):ℂ)*χ (-x))*
        (∑ v,(w (y-A v):ℂ)*χ v))/(normalizer A w y:ℂ) := by
  classical
  let L : ℂ := ∑ v,(kernel A w 0 v:ℂ)*χ v
  calc
    _ = ∑ x : G,χ (-x)*(χ x*L) := by simp [← mul_assoc,hunit,L]
    _ = ∑ x : G,∑ v : G,χ (-x)*(kernel A w x v:ℂ)*χ v := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← actual_character_eigen A w χ hm x,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = ∑ x : G,∑ v : G,∑ y : H,
      (((w (y-A x):ℂ)*χ (-x))*((w (y-A v):ℂ)*χ v))/(normalizer A w y:ℂ) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro v _
      simp only [kernel,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_mul,
        Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = ∑ y : H,∑ x : G,∑ v : G,
      (((w (y-A x):ℂ)*χ (-x))*((w (y-A v):ℂ)*χ v))/(normalizer A w y:ℂ) := by
      calc
        _ = ∑ x : G,∑ y : H,∑ v : G,
          (((w (y-A x):ℂ)*χ (-x))*((w (y-A v):ℂ)*χ v))/(normalizer A w y:ℂ) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum,Finset.sum_div]

end RC124
