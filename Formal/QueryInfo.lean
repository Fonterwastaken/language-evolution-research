import Formal.InventoryFrontier

set_option autoImplicit false
open scoped BigOperators
namespace RC109Info

noncomputable def det {X Y : Type*} (f : X → Y) (x : X) (y : Y) : ℝ := by
  classical
  exact if f x=y then 1 else 0

noncomputable def oneLabel {X : Type*} (u x : X) : ℝ := by
  classical
  exact if x=u then 1 else 0

theorem det_row {X Y : Type*} [Fintype Y] (f : X → Y) (x : X) : ∑ y,det f x y=1 := by
  classical
  simp [det]

theorem one_mass {X Y : Type*} [Fintype X] (p : X → ℝ) (f : X → Y) (u : X) (y : Y) :
    ∑ x,p x*oneLabel u x*det f x y = p u*det f u y := by
  classical
  rw [Finset.sum_eq_single u]
  · simp [oneLabel]
  · intro x _ hx
    simp [oneLabel,hx]
  · simp

theorem singleton_tv_formula {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (f : X → Y) (u v : X) :
    RC103.labelledTV p (det f) (oneLabel u) (oneLabel v) = ∑ y, |p u*det f u y-p v*det f v y| := by
  rw [RC108TV.labelledTV_contrast]
  apply Finset.sum_congr rfl
  intro y _
  unfold RC108.contrast
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,one_mass]

theorem singleton_tv_same {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (f : X → Y) (u v : X) (h : f u=f v) :
    RC103.labelledTV p (det f) (oneLabel u) (oneLabel v)=|p u-p v| := by
  classical
  rw [singleton_tv_formula]
  calc
    _ = ∑ y,|p u-p v| * det f v y := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : f v=y <;> simp [det,h,hy]
    _ = _ := by rw [← Finset.mul_sum,det_row,mul_one]

theorem singleton_tv_separate {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (f : X → Y) (u v : X)
    (hu : 0 ≤ p u) (hv : 0 ≤ p v) (h : f u≠f v) :
    RC103.labelledTV p (det f) (oneLabel u) (oneLabel v)=p u+p v := by
  classical
  rw [singleton_tv_formula]
  calc
    _ = ∑ y,(p u*det f u y+p v*det f v y) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : f u=y
      · have hz : f v≠y := by intro hh; exact h (hy.trans hh.symm)
        simp [det,hy,hz,abs_of_nonneg hu]
      · by_cases hz : f v=y
        · simp [det,hy,hz,abs_of_nonneg hv]
        · simp [det,hy,hz]
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,det_row,det_row,mul_one,mul_one]

-- If a full transcript distinguishes two same-action scenes, the singleton meanings
-- give a strict information gap even when scene probabilities are unequal.
theorem same_action_split_strict {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p : X → ℝ) (f : X → Y) (a : X → Z) (u v : X) (hu : 0<p u) (hv : 0<p v)
    (hf : f u≠f v) (ha : a u=a v) :
    RC103.labelledTV p (det a) (oneLabel u) (oneLabel v) < RC103.labelledTV p (det f) (oneLabel u) (oneLabel v) := by
  rw [singleton_tv_same p a u v ha,singleton_tv_separate p f u v (le_of_lt hu) (le_of_lt hv) hf]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

-- Equality of every singleton-pair experiment is enough to rule out extra
-- information within each action fiber. This is the necessary direction of
-- the universal cut threshold (the other direction is a deterministic inverse).
theorem universal_no_extra_split {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p : X → ℝ) (f : X → Y) (a : X → Z) (hp : ∀ x,0<p x)
    (h : ∀ u v,RC103.labelledTV p (det f) (oneLabel u) (oneLabel v)=RC103.labelledTV p (det a) (oneLabel u) (oneLabel v)) :
    ∀ u v,a u=a v → f u=f v := by
  intro u v ha
  by_contra hf
  have hh := same_action_split_strict p f a u v (hp u) (hp v) hf ha
  rw [h u v] at hh
  exact (lt_irrefl _ hh)

-- A public coin tags the chosen experiment, hence total variation averages
-- exactly, not merely by the usual convexity inequality for hidden mixtures.
noncomputable def tagged {X Y I : Type*} (w : I → ℝ) (Q : I → X → Y → ℝ) (x : X) (z : I × Y) : ℝ :=
  w z.1*Q z.1 x z.2

theorem public_mixture_tv {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    (p b d : X → ℝ) (w : I → ℝ) (Q : I → X → Y → ℝ) (hw : ∀ i,0≤w i) :
    RC103.labelledTV p (tagged w Q) b d=∑ i,w i*RC103.labelledTV p (Q i) b d := by
  rw [RC108TV.labelledTV_contrast,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [RC108TV.labelledTV_contrast,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have he : RC108.contrast p (fun x => b x-d x) (fun x => tagged w Q x (i,y)) = w i*RC108.contrast p (fun x => b x-d x) (fun x => Q i x y) := by
    unfold RC108.contrast tagged
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he,abs_mul,abs_of_nonneg (hw i)]

end RC109Info
