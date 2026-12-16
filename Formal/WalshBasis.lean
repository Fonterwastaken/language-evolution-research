import Formal.Spectral

set_option autoImplicit false
open scoped BigOperators
namespace RC109Walsh

noncomputable def sign (a b : Bool) : ℝ := if a && b then -1 else 1
noncomputable def walsh {I : Type*} [Fintype I] [DecidableEq I] (s x : I → Bool) : ℝ := ∏ i,sign (s i) (x i)

theorem sign_symm (a b : Bool) : sign a b=sign b a := by cases a <;> cases b <;> rfl

theorem walsh_symm {I : Type*} [Fintype I] [DecidableEq I] (a b : I → Bool) : walsh a b=walsh b a := by
  unfold walsh
  apply Finset.prod_congr rfl
  intro i _
  exact sign_symm _ _

theorem walsh_square {I : Type*} [Fintype I] [DecidableEq I] (a x : I → Bool) : walsh a x*walsh a x=1 := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  have he : ∀ i, sign (a i) (x i)*sign (a i) (x i)=1 := by
    intro i
    cases a i <;> cases x i <;> norm_num [sign]
  simp [he]

noncomputable def flip {I : Type*} (j : I) (x : I → Bool) : I → Bool := by
  classical
  exact fun i => if i=j then !x i else x i

theorem flip_twice {I : Type*} (j : I) (x : I → Bool) : flip j (flip j x)=x := by
  classical
  funext i
  by_cases h : i=j <;> simp [flip,h]

noncomputable def flipEquiv {I : Type*} (j : I) : (I → Bool) ≃ (I → Bool) :=
  ⟨flip j,flip j,flip_twice j,flip_twice j⟩

theorem walsh_flip {I : Type*} [Fintype I] [DecidableEq I] (s x : I → Bool) (j : I) :
    walsh s (flip j x)=(if s j then -1 else 1)*walsh s x := by
  classical
  let z := Finset.univ.erase j
  have hprod : ∏ i ∈ z, sign (s i) (flip j x i) = ∏ i ∈ z,sign (s i) (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i≠j := (Finset.mem_erase.mp hi).1
    simp [flip,hne]
  have h1 : (∏ i ∈ z,sign (s i) (flip j x i))*sign (s j) (flip j x j)=walsh s (flip j x) := by
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  have h2 : (∏ i ∈ z,sign (s i) (x i))*sign (s j) (x j)=walsh s x := by
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  rw [← h1,← h2,hprod]
  have hh : sign (s j) (flip j x j)=(if s j then -1 else 1)*sign (s j) (x j) := by
    cases hs : s j <;> cases hx : x j <;> norm_num [sign,flip,hs,hx]
  rw [hh]
  ring

-- Orthogonality of the actual sign cube, not an assumed orthonormal basis.
theorem walsh_orthogonal {I : Type*} [Fintype I] [DecidableEq I] (a b : I → Bool) :
    (∑ x : I → Bool,walsh a x*walsh b x)=if a=b then (Fintype.card (I → Bool):ℝ) else 0 := by
  classical
  by_cases h : a=b
  · subst b
    simp [walsh_square]
  · rw [if_neg h]
    have he : ∃ j,a j≠b j := by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    obtain ⟨j,hj⟩ := he
    have hp : ∀ x : I → Bool, walsh a (flip j x)*walsh b (flip j x)= -(walsh a x*walsh b x) := by
      intro x
      rw [walsh_flip,walsh_flip]
      cases ha : a j <;> cases hb : b j <;> simp_all <;> ring
    have hs := (flipEquiv j).sum_comp (fun x => walsh a x*walsh b x)
    change (∑ x,walsh a (flip j x)*walsh b (flip j x))=∑ x,walsh a x*walsh b x at hs
    simp only [hp,Finset.sum_neg_distrib] at hs
    linarith

-- Unnormalized inversion. Dividing by the positive cardinality gives the
-- complete Walsh expansion, with no separate completeness hypothesis.
theorem walsh_inversion {I : Type*} [Fintype I] [DecidableEq I] (f : (I → Bool) → ℝ) (x : I → Bool) :
    (∑ s : I → Bool,(∑ y : I → Bool,walsh s y*f y)*walsh s x)=(Fintype.card (I → Bool):ℝ)*f x := by
  classical
  calc
    _ = ∑ s : I → Bool,∑ y : I → Bool,f y*(walsh y s*walsh x s) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      rw [walsh_symm y s,walsh_symm x s]
      ring
    _ = ∑ y : I → Bool,f y*(∑ s : I → Bool,walsh y s*walsh x s) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [walsh_orthogonal,mul_ite,mul_comm]

-- Exact Parseval identity in unnormalized coordinates, derived from inversion.
theorem walsh_parseval {I : Type*} [Fintype I] [DecidableEq I] (f : (I → Bool) → ℝ) :
    (∑ s : I → Bool,(∑ y : I → Bool,walsh s y*f y)^2)=(Fintype.card (I → Bool):ℝ)*(∑ x : I → Bool,(f x)^2) := by
  classical
  calc
    _ = ∑ s : I → Bool,∑ x : I → Bool,f x*((∑ y : I → Bool,walsh s y*f y)*walsh s x) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [pow_two,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x : I → Bool,f x*(∑ s : I → Bool,(∑ y : I → Bool,walsh s y*f y)*walsh s x) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [walsh_inversion,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

-- Cancellation on a finite group whenever a real sign character is nontrivial.
theorem character_cancel {G : Type*} [Group G] [Fintype G] (χ : G → ℝ) (g : G)
    (hm : ∀ a b,χ (a*b)=χ a*χ b) (hg : χ g = -1) : ∑ x,χ x=0 := by
  have h := Equiv.sum_comp (Equiv.mulLeft g) χ
  change (∑ x,χ (g*x))=∑ x,χ x at h
  simp only [hm,hg,neg_one_mul,Finset.sum_neg_distrib] at h
  linarith

-- Syndrome-conditioned independent forward/posterior noise draws yield the
-- square of the conditional character moment. This is the binary real form.
theorem syndrome_square {C E : Type*} [Fintype C] [Fintype E] (w : C → ℝ) (p : C → E → ℝ) (χ : E → ℝ) :
    (∑ c, w c*(∑ x,∑ y,p c x*p c y*χ x*χ y))=∑ c,w c*(∑ x,p c x*χ x)^2 := by
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

end RC109Walsh
