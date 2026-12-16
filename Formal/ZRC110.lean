import Formal.QueryInfo
import Formal.WalshBasis

set_option autoImplicit false
open scoped BigOperators
namespace RC110

-- Exact excess information in a visible first query, even with a hidden later seed.
theorem root_gap {X I : Type*} [Fintype X] [Fintype I]
    (p : X → ℝ) (q : I → X → Bool) (w : I → ℝ) (u v : X)
    (hu : 0 ≤ p u) (hv : 0 ≤ p v) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i=1) :
    RC103.labelledTV p (RC109Info.tagged w (fun i => RC109Info.det (q i)))
      (RC109Info.oneLabel u) (RC109Info.oneLabel v) =
      |p u-p v|+(p u+p v-|p u-p v|)*(∑ i, w i*(if q i u=q i v then 0 else 1)) := by
  rw [RC109Info.public_mixture_tv _ _ _ _ _ hw]
  calc
    _ = ∑ i, (w i*|p u-p v|+(p u+p v-|p u-p v|)*(w i*(if q i u=q i v then 0 else 1))) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : q i u=q i v
      · rw [RC109Info.singleton_tv_same p (q i) u v h,if_pos h]
        ring
      · rw [RC109Info.singleton_tv_separate p (q i) u v hu hv h,if_neg h]
        ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul,← Finset.mul_sum]

theorem root_positive_gap {X I : Type*} [Fintype X] [Fintype I]
    (p : X → ℝ) (q : I → X → Bool) (w : I → ℝ) (u v : X) (j : I)
    (hu : 0 < p u) (hv : 0 < p v) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i=1)
    (hj : 0 < w j) (hd : q j u≠q j v) :
    |p u-p v| < RC103.labelledTV p (RC109Info.tagged w (fun i => RC109Info.det (q i)))
      (RC109Info.oneLabel u) (RC109Info.oneLabel v) := by
  classical
  rw [root_gap p q w u v (le_of_lt hu) (le_of_lt hv) hw hs]
  have hgap : 0 < p u+p v-|p u-p v| := by
    have hh : |p u-p v| < p u+p v := abs_lt.mpr ⟨by linarith,by linarith⟩
    linarith
  have hsum : w j ≤ ∑ i, w i*(if q i u=q i v then 0 else 1) := by
    have h := Finset.single_le_sum (f := fun i => w i*(if q i u=q i v then 0 else 1))
      (fun i _ => mul_nonneg (hw i) (by split_ifs <;> norm_num)) (Finset.mem_univ j)
    simpa [hd] using h
  linarith [mul_pos hgap (lt_of_lt_of_le hj hsum)]

-- All nonconstant compatible binary roots equal the action or its complement.
theorem binary_root_classify {X : Type*} (a q : X → Bool) (u v : X)
    (hu : a u=false) (hv : a v=true) (hne : q u≠q v)
    (h : ∀ x y, a x=a y → q x=q y) :
    q=a ∨ q=(fun x => !a x) := by
  cases hqu : q u <;> cases hqv : q v
  · exact False.elim (hne (hqu.trans hqv.symm))
  · left
    funext x
    cases hx : a x
    · exact (h x u (hx.trans hu.symm)).trans hqu
    · exact (h x v (hx.trans hv.symm)).trans hqv
  · right
    funext x
    cases hx : a x
    · simpa [hx] using (h x u (hx.trans hu.symm)).trans hqu
    · simpa [hx] using (h x v (hx.trans hv.symm)).trans hqv
  · exact False.elim (hne (hqu.trans hqv.symm))

-- Finite multiway MAP risk: the star at a maximizer is exactly the residual.
theorem map_star {I : Type*} [Fintype I] [DecidableEq I] (L : I → ℝ) (k : I)
    (hk : ∀ i, L i≤L k) :
    (∑ i ∈ Finset.univ.erase k, min (L i) (L k))=(∑ i,L i)-L k := by
  calc
    _ = ∑ i ∈ Finset.univ.erase k,L i := by
      apply Finset.sum_congr rfl
      intro i _
      exact min_eq_left (hk i)
    _ = _ := by
      have h := Finset.sum_erase_add Finset.univ L (Finset.mem_univ k)
      linarith

theorem map_pair_lower {I : Type*} [Fintype I] [DecidableEq I] (L : I → ℝ)
    (k i j : I) (hij : i≠j) (hp : ∀ i,0≤L i) :
    min (L i) (L j)≤(∑ i,L i)-L k := by
  have he : (∑ x ∈ Finset.univ.erase k,L x)=(∑ x,L x)-L k := by
    have h := Finset.sum_erase_add Finset.univ L (Finset.mem_univ k)
    linarith
  rw [← he]
  by_cases hi : i=k
  · have hj : j≠k := by intro h; exact hij (hi.trans h.symm)
    exact le_trans (min_le_right _ _) (Finset.single_le_sum (fun x _ => hp x) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩))
  · exact le_trans (min_le_left _ _) (Finset.single_le_sum (fun x _ => hp x) (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩))

-- Translation-invariant kernels act diagonally on every complex character.
theorem convolution_character {G : Type*} [Fintype G] [Mul G]
    (μ χ : G → ℂ) (hm : ∀ x z,χ (x*z)=χ x*χ z) (x : G) :
    (∑ z, μ z*χ (x*z))=χ x*(∑ z,μ z*χ z) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [hm]
  ring

-- Complex conditional character factorization, without a rank assumption.
theorem complex_syndrome_factor {C E : Type*} [Fintype C] [Fintype E]
    (w : C → ℂ) (p : C → E → ℂ) (χ ψ : E → ℂ) :
    (∑ c,w c*(∑ x,∑ y,p c x*p c y*χ x*ψ y)) =
      ∑ c,w c*((∑ x,p c x*χ x)*(∑ y,p c y*ψ y)) := by
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

-- Sharp two-report endpoint comparison for unequal error rates.
theorem unequal_endpoint_order (a b : ℝ) (ha : 0≤a) (hb : b≤1/2)
    (h1 : 0<a+b) (h2 : 0<a+1-b) :
    1-4*a*(1-b)/(a+1-b) ≤ 1-4*a*b/(a+b) := by
  have h : b/(a+b) ≤ (1-b)/(a+1-b) := by
    apply (div_le_div_iff₀ h1 h2).mpr
    nlinarith only [mul_nonneg ha (show 0≤1-2*b by linarith)]
  have hh := mul_le_mul_of_nonneg_left h (show 0≤4*a by linarith)
  linarith only [hh, show 4*a*(b/(a+b))=4*a*b/(a+b) by ring,
    show 4*a*((1-b)/(a+1-b))=4*a*(1-b)/(a+1-b) by ring]

end RC110
