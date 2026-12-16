import Formal.WalshBasis

set_option autoImplicit false
open scoped BigOperators
namespace RC122Posterior

-- The Bayes normalizer and return kernel of the actual additive-noise model.
-- Uniform prior cancels in Bayes' formula. Division by zero gives zero on
-- impossible observation columns.
noncomputable def normalizer {G H : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup H] (A : G →+ H) (w : H → ℝ) (y : H) : ℝ :=
  ∑ x, w (y-A x)

noncomputable def kernel {G H : Type*} [Fintype G] [Fintype H] [AddCommGroup G]
    [AddCommGroup H] (A : G →+ H) (w : H → ℝ) (x x' : G) : ℝ :=
  ∑ y, w (y-A x)*w (y-A x')/normalizer A w y

def shift {G : Type*} [AddCommGroup G] (g : G) : G ≃ G :=
  ⟨fun x => x+g,fun x => x-g,by intro x; exact add_sub_cancel_right x g,by intro x; exact sub_add_cancel x g⟩

theorem normalizer_shift {G H : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup H] (A : G →+ H) (w : H → ℝ) (y : H) (g : G) :
    normalizer A w (y+A g)=normalizer A w y := by
  unfold normalizer
  calc
    _ = ∑ x, w (y+A g-A (x+g)) := by
      exact ((shift g).sum_comp (fun x => w (y+A g-A x))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [map_add]
      congr 1
      abel

theorem kernel_shift {G H : Type*} [Fintype G] [Fintype H] [AddCommGroup G]
    [AddCommGroup H] (A : G →+ H) (w : H → ℝ) (x x' g : G) :
    kernel A w (x+g) (x'+g)=kernel A w x x' := by
  unfold kernel
  calc
    _ = ∑ y, w (y+A g-A (x+g))*w (y+A g-A (x'+g))/normalizer A w (y+A g) := by
      exact ((shift (A g)).sum_comp (fun y =>
        w (y-A (x+g))*w (y-A (x'+g))/normalizer A w y)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      have h1 : y+A g-A (x+g)=y-A x := by rw [map_add]; abel
      have h2 : y+A g-A (x'+g)=y-A x' := by rw [map_add]; abel
      rw [h1,h2,normalizer_shift]

theorem kernel_symmetric {G H : Type*} [Fintype G] [Fintype H] [AddCommGroup G]
    [AddCommGroup H] (A : G →+ H) (w : H → ℝ) (x x' : G) :
    kernel A w x x'=kernel A w x' x := by
  unfold kernel
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem kernel_invisible {G H : Type*} [Fintype G] [Fintype H] [AddCommGroup G]
    [AddCommGroup H] (A : G →+ H) (w : H → ℝ) (x v z : G) (hz : A z=0) :
    kernel A w x (v+z)=kernel A w x v := by
  simp [kernel,map_add,hz]

-- Complex character eigenfunction of the actual posterior-return kernel,
-- not merely a supplied convolution operator.
theorem actual_character_eigen {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] (A : G →+ H) (w : H → ℝ)
    (χ : G → ℂ) (hm : ∀ a b,χ (a+b)=χ a*χ b) (x : G) :
    (∑ y,(kernel A w x y:ℂ)*χ y)=χ x*(∑ z,(kernel A w 0 z:ℂ)*χ z) := by
  calc
    _ = ∑ z,(kernel A w x (z+x):ℂ)*χ (z+x) :=
      ((shift x).sum_comp (fun y => (kernel A w x y:ℂ)*χ y)).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      have hk : kernel A w x (z+x)=kernel A w 0 z := by
        simpa using kernel_shift A w 0 z x
      rw [hk,hm]
      ring

-- Any character nontrivial on the kernel of A has eigenvalue zero.
theorem invisible_character_zero {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] (A : G →+ H) (w : H → ℝ)
    (χ : G → ℂ) (hm : ∀ a b,χ (a+b)=χ a*χ b)
    (z : G) (hz : A z=0) (hn : χ z≠1) :
    (∑ v,(kernel A w 0 v:ℂ)*χ v)=0 := by
  let L : ℂ := ∑ v,(kernel A w 0 v:ℂ)*χ v
  have he : L*χ z=L := by
    calc
      _ = ∑ v,(kernel A w 0 (v+z):ℂ)*χ (v+z) := by
        unfold L
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        rw [kernel_invisible A w 0 v z hz,hm]
        ring
      _ = L := (shift z).sum_comp (fun v => (kernel A w 0 v:ℂ)*χ v)
  have hzero : L*(χ z-1)=0 := by rw [mul_sub,mul_one,he,sub_self]
  exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hn)

-- Unit mass of the real return kernel follows from actual Bayes normalization,
-- with impossible columns handled explicitly by nonnegativity.
theorem kernel_row {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] (A : G →+ H) (w : H → ℝ)
    (hw : ∀ y,0≤w y) (hs : ∑ y,w y=1) (x : G) :
    ∑ v,kernel A w x v=1 := by
  classical
  unfold kernel
  rw [Finset.sum_comm]
  calc
    _ = ∑ y,w (y-A x) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : normalizer A w y=0
      · have hx : w (y-A x)=0 := by
          have hh : w (y-A x)≤normalizer A w y := by
            unfold normalizer
            exact Finset.single_le_sum (fun j _ => hw (y-A j)) (Finset.mem_univ x)
          rw [h] at hh
          exact le_antisymm hh (hw _)
        simp [h,hx]
      · calc
          _ = (w (y-A x)/normalizer A w y)*normalizer A w y := by
            unfold normalizer
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro v _
            ring
          _ = _ := by field_simp [h]
    _ = 1 := by
      have h := (shift (-A x)).sum_comp w
      change (∑ y,w (y+(-A x)))=∑ y,w y at h
      simpa only [sub_eq_add_neg,hs] using h

end RC122Posterior
