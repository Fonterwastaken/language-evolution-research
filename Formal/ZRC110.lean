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

-- The visible root is a garbling of the actual full observation channel.
-- Universal singleton equality therefore excludes every positive-probability
-- root that splits a single action class.
theorem visible_root_compatible {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y]
    (p : X → ℝ) (a : X → Bool) (q : I → X → Bool) (w : I → ℝ)
    (Q : X → Y → ℝ) (G : Y → I × Bool → ℝ)
    (hp : ∀ x,0<p x) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1)
    (hG : ∀ y z,0≤G y z) (hr : ∀ y,∑ z,G y z=1)
    (hproj : RC102.garble Q G=RC109Info.tagged w (fun i => RC109Info.det (q i)))
    (hprivacy : ∀ u v,RC103.labelledTV p Q (RC109Info.oneLabel u) (RC109Info.oneLabel v)=
      RC103.labelledTV p (RC109Info.det a) (RC109Info.oneLabel u) (RC109Info.oneLabel v))
    (j : I) (hj : 0<w j) (u v : X) (ha : a u=a v) :
    q j u=q j v := by
  by_contra hd
  have h1 := root_positive_gap p q w u v j (hp u) (hp v) hw hs hj hd
  have h2 := RC108TV.labelledTV_garble p Q G (RC109Info.oneLabel u) (RC109Info.oneLabel v) hG hr
  rw [hproj,hprivacy u v,RC109Info.singleton_tv_same p a u v ha] at h2
  exact (not_lt_of_ge h2) h1

def orient {X : Type*} (x0 : X) (q : X → Bool) : X → Bool :=
  fun x => if q x0 then !q x else q x

theorem orient_cut {X : Type*} (x0 : X) (q cut : X → Bool)
    (h0 : cut x0=false) (h : q=cut ∨ q=(fun x => !cut x)) :
    orient x0 q=cut := by
  rcases h with h|h
  · rw [h]
    funext x
    simp [orient,h0]
  · rw [h]
    funext x
    simp [orient,h0]

-- Canonicalize up to complement; no artificial cost for storing a negated cut.
theorem cut_capacity_mod_complement {X P I : Type*} [Fintype P] [Fintype I]
    (x0 : X) (cut : P → X → Bool) (pred : I → X → Bool) (root : P → I)
    (h0 : ∀ t,cut t x0=false) (hc : Function.Injective cut)
    (hr : ∀ t,pred (root t)=cut t ∨ pred (root t)=(fun x => !cut t x)) :
    Fintype.card P≤Fintype.card I := by
  exact RC109.cut_budget cut (fun j => orient x0 (pred j)) root hc
    (fun t => orient_cut x0 (pred (root t)) (cut t) (h0 t) (hr t))

-- Integrated finite-observation lower bound, and an ordered-pair upper bound
-- (the latter is intentionally not claimed as the sharp unordered bound).
theorem map_ordered_upper {I : Type*} [Fintype I] [DecidableEq I] (L : I → ℝ)
    (k : I) (hp : ∀ i,0≤L i) (hk : ∀ i,L i≤L k) :
    (∑ i,L i)-L k ≤ ∑ j,∑ i ∈ Finset.univ.erase j,min (L i) (L j) := by
  rw [← map_star L k hk]
  exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun i _ => le_min (hp i) (hp j))) (Finset.mem_univ k)

theorem integrated_pair_lower {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]
    (L : Y → I → ℝ) (k : Y → I) (i j : I) (hij : i≠j) (hp : ∀ y i,0≤L y i) :
    (∑ y,min (L y i) (L y j))≤∑ y,((∑ h,L y h)-L y (k y)) := by
  exact Finset.sum_le_sum (fun y _ => map_pair_lower (L y) (k y) i j hij (hp y))

end RC110
