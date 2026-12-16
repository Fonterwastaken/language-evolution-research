import Formal.RC136Syndrome

set_option autoImplicit false
open scoped BigOperators Classical
namespace RC140
open RC122Posterior RC136Syndrome

-- Obtain the Fourier multiplier directly from the actual Bayes kernel.
theorem actual_multiplier {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] (A : G →+ H) (w : H → ℝ) (χ : G → ℂ) :
    (∑ v,(kernel A w 0 v:ℂ)*χ v)=
      ∑ y,(w y:ℂ)*(∑ v,(w (y-A v):ℂ)*χ v)/(normalizer A w y:ℂ) := by
  classical
  calc
    _ = ∑ v : G,∑ y : H,
      ((w y:ℂ)*((w (y-A v):ℂ)*χ v))/(normalizer A w y:ℂ) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [kernel,map_zero,sub_zero,Complex.ofReal_sum,Complex.ofReal_div,
        Complex.ofReal_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      simp only [div_eq_mul_inv]
      ring
    _ = ∑ y : H,∑ v : G,
      ((w y:ℂ)*((w (y-A v):ℂ)*χ v))/(normalizer A w y:ℂ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum,Finset.sum_div]

theorem fiberWeight_pos {G H : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup H] (A : G →+ H) : 0<(fiberWeight A 0:ℝ) := by
  classical
  unfold fiberWeight
  have hh : (if A 0=0 then (1:ℝ) else 0)≤
      ∑ x : G,if A x=0 then (1:ℝ) else 0 :=
    Finset.single_le_sum (f := fun j : G => if A j=0 then (1:ℝ) else 0)
      (fun j _ => by change 0 ≤ (if A j=0 then (1:ℝ) else 0); split_ifs <;> norm_num) (Finset.mem_univ (0:G))
  have h1 : (1:ℝ) ≤ ∑ x : G,if A x=0 then (1:ℝ) else 0 := by
    simpa using hh
  linarith only [h1]

theorem fiberWeight_cast {G H : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup H] (A : G →+ H) (y : H) :
    ((fiberWeight A y:ℝ):ℂ)=(fiberWeight A y:ℂ) := by
  classical
  unfold fiberWeight
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> norm_num

-- Cancellation is valid on impossible columns as well (Lean 0/0=0).
theorem cancel_fiber (a b c k : ℂ) (hk : k≠0) :
    a*(k*b)/(k*c)=a*b/c := by
  by_cases hc : c=0
  · simp [hc]
  · field_simp [hk,hc] <;> ring

-- Character formula entirely on the image, with actual kernel and no
-- extension of the character or assumed spectral normalizer.
theorem actual_image_multiplier {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] (A : G →+ H) (w : H → ℝ)
    (χ : G → ℂ) (hm : ∀ x y,χ (x+y)=χ x*χ y)
    (hk : ∀ x,A x=0 → χ x=1) :
    (∑ v,(kernel A w 0 v:ℂ)*χ v)=
      ∑ y,(w y:ℂ)*(∑ h,if ∃ x,A x=h then (w (y-h):ℂ)*imageChar A χ h else 0)/
        ((∑ h,if ∃ x,A x=h then w (y-h) else 0:ℝ):ℂ) := by
  classical
  rw [actual_multiplier]
  apply Finset.sum_congr rfl
  intro y _
  rw [moment_image_factor A w χ hm hk y,normalizer_image_factor A w y,
    Complex.ofReal_mul,fiberWeight_cast]
  have hpos := fiberWeight_pos A
  have hc : (fiberWeight A 0:ℂ)≠0 := by
    rw [← fiberWeight_cast A 0]
    exact_mod_cast (ne_of_gt hpos)
  exact cancel_fiber _ _ _ _ hc

end RC140
