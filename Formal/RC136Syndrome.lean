import Formal.RC122Posterior

set_option autoImplicit false
open scoped BigOperators Classical
namespace RC136Syndrome
open RC122Posterior

-- No extension of a character to the whole observation group is required.
-- On the image its value is independent of the chosen preimage.
noncomputable def imageChar {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (A : G →+ H) (χ : G → ℂ) (y : H) : ℂ := by
  classical
  exact if h : ∃ x, A x=y then χ (Classical.choose h) else 0

theorem character_same_fiber {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (A : G →+ H) (χ : G → ℂ) (hm : ∀ x y,χ (x+y)=χ x*χ y)
    (hk : ∀ x,A x=0 → χ x=1) (x y : G) (h : A x=A y) : χ x=χ y := by
  have hz : A (x-y)=0 := by rw [map_sub,h,sub_self]
  calc
    χ x=χ (x-y+y) := by rw [sub_add_cancel]
    _ = χ (x-y)*χ y := hm _ _
    _ = χ y := by rw [hk _ hz,one_mul]

theorem imageChar_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (A : G →+ H) (χ : G → ℂ) (hm : ∀ x y,χ (x+y)=χ x*χ y)
    (hk : ∀ x,A x=0 → χ x=1) (x : G) : imageChar A χ (A x)=χ x := by
  classical
  let h : ∃ y,A y=A x := ⟨x,rfl⟩
  unfold imageChar
  rw [dif_pos h]
  exact character_same_fiber A χ hm hk _ _ (Classical.choose_spec h)

noncomputable def fiberWeight {G H R : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup H] [CommSemiring R] (A : G →+ H) (y : H) : R := by
  classical
  exact ∑ x, if A x=y then 1 else 0

theorem finite_push_sum {G H R : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] [CommSemiring R]
    (A : G →+ H) (f : H → R) :
    (∑ x,f (A x))=∑ y,(fiberWeight A y:R)*f y := by
  classical
  calc
    _ = ∑ x,∑ y,(if A x=y then (1:R) else 0)*f y := by
      apply Finset.sum_congr rfl
      intro x _
      simp [ite_mul]
    _ = ∑ y,∑ x,(if A x=y then (1:R) else 0)*f y := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [fiberWeight,Finset.sum_mul]

theorem fiberWeight_image {G H R : Type*} [Fintype G]
    [AddCommGroup G] [AddCommGroup H] [CommSemiring R]
    (A : G →+ H) (g : G) : (fiberWeight A (A g):R)=fiberWeight A 0 := by
  classical
  unfold fiberWeight
  calc
    _ = ∑ x,if A (x+g)=A g then (1:R) else 0 :=
      ((shift g).sum_comp (fun x => if A x=A g then (1:R) else 0)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp [map_add]

theorem sum_image_factor {G H R : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] [CommSemiring R]
    (A : G →+ H) (f : H → R) :
    (∑ x,f (A x))=(fiberWeight A 0:R)*
      (∑ y, if ∃ x,A x=y then f y else 0) := by
  classical
  rw [finite_push_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : ∃ x,A x=y
  · obtain ⟨g,hg⟩ := hy
    subst y
    rw [fiberWeight_image A g]
    simp
  · have hn (x : G) : A x≠y := fun h => hy ⟨x,h⟩
    simp [fiberWeight,hn,hy]

theorem normalizer_image_factor {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] (A : G →+ H) (w : H → ℝ) (y : H) :
    normalizer A w y=(fiberWeight A 0:ℝ)*
      (∑ h, if ∃ x,A x=h then w (y-h) else 0) := by
  exact sum_image_factor A (fun h => w (y-h))

theorem moment_image_factor {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] (A : G →+ H) (w : H → ℝ)
    (χ : G → ℂ) (hm : ∀ x y,χ (x+y)=χ x*χ y)
    (hk : ∀ x,A x=0 → χ x=1) (y : H) :
    (∑ x,(w (y-A x):ℂ)*χ x)=(fiberWeight A 0:ℂ)*
      (∑ h, if ∃ x,A x=h then (w (y-h):ℂ)*imageChar A χ h else 0) := by
  calc
    _ = ∑ x,(w (y-A x):ℂ)*imageChar A χ (A x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [imageChar_apply A χ hm hk x]
    _ = _ := sum_image_factor A (fun h => (w (y-h):ℂ)*imageChar A χ h)

end RC136Syndrome
