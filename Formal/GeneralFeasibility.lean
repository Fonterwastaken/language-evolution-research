import Formal.Coupling

set_option autoImplicit false
open scoped BigOperators
namespace RC108Feasibility

-- Exact conversion of a joint nonnegative mass array to a common observation channel,
-- including zero prior states. The fallback w is an arbitrary probability row.
noncomputable def channel {X Y : Type*} (p : X → ℝ) (w : Y → ℝ) (t : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  if p x = 0 then w y else t x y/p x

theorem mass_zero {X Y : Type*} [Fintype Y] (p : X → ℝ) (t : X → Y → ℝ)
    (ht : ∀ x y, 0 ≤ t x y) (hr : ∀ x, ∑ y, t x y=p x) (x : X) (hx : p x=0) (y : Y) : t x y=0 := by
  have h : t x y ≤ ∑ z, t x z := Finset.single_le_sum (f:=t x) (fun z _ => ht x z) (Finset.mem_univ y)
  rw [hr x,hx] at h
  exact le_antisymm h (ht x y)

theorem channel_factorization {X Y : Type*} [Fintype Y] (p : X → ℝ) (w : Y → ℝ) (t : X → Y → ℝ)
    (ht : ∀ x y, 0 ≤ t x y) (hr : ∀ x, ∑ y, t x y=p x) (x : X) (y : Y) :
    p x*channel p w t x y=t x y := by
  unfold channel
  split_ifs with hx
  · rw [hx,zero_mul,mass_zero p t ht hr x hx y]
  · field_simp

theorem channel_stochastic {X Y : Type*} [Fintype Y] (p : X → ℝ) (w : Y → ℝ) (t : X → Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y=1)
    (ht : ∀ x y, 0 ≤ t x y) (hr : ∀ x, ∑ y, t x y=p x) :
    (∀ x y, 0 ≤ channel p w t x y) ∧ (∀ x, ∑ y, channel p w t x y=1) := by
  constructor
  · intro x y
    unfold channel
    split_ifs
    · exact hw y
    · exact div_nonneg (ht x y) (hp x)
  · intro x
    by_cases h : p x=0
    · simp [channel,h,hw1]
    · simp only [channel,h,if_false,← Finset.sum_div,hr x,div_self h]

-- Fixed posterior moment feasibility, with arbitrary finite feature family and
-- arbitrary prescribed posterior vectors; exact equivalence to linear joint-mass constraints.
theorem posterior_lp_iff {X Y I : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (w : Y → ℝ) (f : X → I → ℝ) (v : Y → I → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y=1) :
    (∃ Q : X → Y → ℝ, (∀ x y, 0 ≤ Q x y) ∧ (∀ x, ∑ y, Q x y=1) ∧
      (∀ y, ∑ x, p x*Q x y=w y) ∧ (∀ y i, ∑ x, p x*Q x y*f x i=w y*v y i)) ↔
    (∃ t : X → Y → ℝ, (∀ x y, 0 ≤ t x y) ∧ (∀ x, ∑ y, t x y=p x) ∧
      (∀ y, ∑ x, t x y=w y) ∧ (∀ y i, ∑ x, t x y*f x i=w y*v y i)) := by
  constructor
  · rintro ⟨Q,hQ,hrow,hm,hv⟩
    refine ⟨fun x y => p x*Q x y,fun x y => mul_nonneg (hp x) (hQ x y),?_,hm,hv⟩
    intro x
    rw [← Finset.mul_sum,hrow x,mul_one]
  · rintro ⟨t,ht,hr,hm,hv⟩
    obtain ⟨hn,hs⟩ := channel_stochastic p w t hp hw hw1 ht hr
    refine ⟨channel p w t,hn,hs,?_,?_⟩
    · intro y
      simpa only [channel_factorization p w t ht hr] using hm y
    · intro y i
      simpa only [channel_factorization p w t ht hr] using hv y i

-- Positive-signal construction from finite moment witnesses. The finite family
-- of scores k is centered in both arguments and realizes the specified moments.
noncomputable def perturb {X Y : Type*} (w : Y → ℝ) (k : Y → X → ℝ) (θ : ℝ) (x : X) (y : Y) : ℝ := w y*(1+θ*k y x)

theorem perturb_feasible {X Y I : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (w : Y → ℝ) (f : X → I → ℝ) (v : Y → I → ℝ) (k : Y → X → ℝ) (θ : ℝ)
    (hp1 : ∑ x, p x=1) (hw : ∀ y, 0 ≤ w y) (hw1 : ∑ y, w y=1)
    (hf : ∀ i, ∑ x, p x*f x i=0) (hk1 : ∀ y, ∑ x, p x*k y x=0)
    (hk2 : ∀ x, ∑ y, w y*k y x=0) (hk3 : ∀ y i, ∑ x, p x*k y x*f x i=v y i)
    (hθ : ∀ y x, 0 ≤ 1+θ*k y x) :
    (∀ x y, 0 ≤ perturb w k θ x y) ∧ (∀ x, ∑ y, perturb w k θ x y=1) ∧
      (∀ y, ∑ x, p x*perturb w k θ x y=w y) ∧
      (∀ y i, ∑ x, p x*perturb w k θ x y*f x i=w y*(θ*v y i)) := by
  refine ⟨fun x y => mul_nonneg (hw y) (hθ y x),?_,?_,?_⟩
  · intro x
    calc
      (∑ y, perturb w k θ x y) = ∑ y, (w y+θ*(w y*k y x)) := by
        apply Finset.sum_congr rfl
        intro y _
        unfold perturb
        ring
      _ = 1 := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hw1,hk2 x,mul_zero,add_zero]
  · intro y
    calc
      (∑ x, p x*perturb w k θ x y) = ∑ x, w y*(p x+θ*(p x*k y x)) := by
        apply Finset.sum_congr rfl
        intro x _
        unfold perturb
        ring
      _ = w y := by rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,hp1,hk1 y,mul_zero,add_zero,mul_one]
  · intro y i
    calc
      (∑ x, p x*perturb w k θ x y*f x i) = ∑ x, w y*(p x*f x i+θ*(p x*k y x*f x i)) := by
        apply Finset.sum_congr rfl
        intro x _
        unfold perturb
        ring
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,hf i,hk3 y i,zero_add]

-- Explicit positive signal exists on every finite array, without an unproved bound.
theorem positive_signal {X Y : Type*} [Fintype X] [Fintype Y] (k : Y → X → ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ (∀ y x, 0 ≤ 1+θ*k y x) := by
  let M := ∑ y, ∑ x, |k y x|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have h1 : 0 < 1+M := by linarith
  refine ⟨1/(1+M),by positivity,?_⟩
  intro y x
  have hx : |k y x| ≤ ∑ z, |k y z| := Finset.single_le_sum (f:=fun z => |k y z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  have hy : (∑ z, |k y z|) ≤ M := Finset.single_le_sum (f:=fun z => ∑ x, |k z x|) (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ y)
  have hk := le_trans hx hy
  have hn := neg_abs_le (k y x)
  have hle : -(1+M) ≤ k y x := by linarith
  have hh' : -1 ≤ k y x/(1+M) := by
    apply (le_div_iff₀ h1).mpr
    linarith
  have he : 1/(1+M)*k y x=k y x/(1+M) := by ring
  rw [he]
  linarith

-- Center arbitrary linear moment witnesses without changing the target moments.
-- This is the linear-range criterion underlying Paper 01, expressed directly
-- through finite expectation rather than assuming a Moore-Penrose inverse.
theorem centered_witnesses {X Y I : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (w : Y → ℝ) (f : X → I → ℝ) (v : Y → I → ℝ) (g : Y → X → ℝ)
    (hp1 : ∑ x, p x=1) (hw1 : ∑ y, w y=1) (hf : ∀ i, ∑ x, p x*f x i=0)
    (hv : ∀ i, ∑ y, w y*v y i=0) (hg : ∀ y i, ∑ x, p x*g y x*f x i=v y i) :
    ∃ k : Y → X → ℝ, (∀ y, ∑ x, p x*k y x=0) ∧ (∀ x, ∑ y, w y*k y x=0) ∧
      (∀ y i, ∑ x, p x*k y x*f x i=v y i) := by
  let g' : Y → X → ℝ := fun y x => g y x-∑ z, p z*g y z
  have hmean (y : Y) : ∑ x, p x*g' y x=0 := by
    simp only [g',mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp1,one_mul,sub_self]
  have hmoment (y : Y) (i : I) : ∑ x, p x*g' y x*f x i=v y i := by
    calc
      _ = ∑ x, (p x*g y x*f x i-(p x*f x i)*(∑ z, p z*g y z)) := by
        apply Finset.sum_congr rfl
        intro x _
        unfold g'
        ring
      _ = _ := by rw [Finset.sum_sub_distrib,hg y i,← Finset.sum_mul,hf i,zero_mul,sub_zero]
  let k : Y → X → ℝ := fun y x => g' y x-∑ z, w z*g' z x
  refine ⟨k,?_,?_,?_⟩
  · intro y
    have he : (∑ x, p x*(∑ z, w z*g' z x)) = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ = ∑ z, w z*(∑ x, p x*g' z x) := by
          rw [show (∑ z, w z*(∑ x, p x*g' z x)) = ∑ z, ∑ x, w z*(p x*g' z x) by simp only [Finset.mul_sum]]
          apply Finset.sum_congr rfl
          intro z _
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = 0 := by simp [hmean]
    simp only [k,mul_sub,Finset.sum_sub_distrib,hmean y,he,sub_zero]
  · intro x
    simp only [k,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw1,one_mul,sub_self]
  · intro y i
    calc
      (∑ x, p x*k y x*f x i) = ∑ x, (p x*g' y x*f x i-p x*f x i*(∑ z,w z*g' z x)) := by
        apply Finset.sum_congr rfl
        intro x _
        unfold k
        ring
      _ = v y i - ∑ z, w z*v z i := by
        rw [Finset.sum_sub_distrib,hmoment y i]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        rw [← hmoment z i,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [hv i,sub_zero]

-- Exact small positive signal iff each specified posterior direction is in
-- the range of the finite moment map; assumes mean-zero directions and fixed
-- positive output weights. This avoids a pseudoinverse as a proof obligation.
theorem positive_feasibility_iff {X Y I : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (w : Y → ℝ) (f : X → I → ℝ) (v : Y → I → ℝ)
    (hp1 : ∑ x, p x=1) (hw : ∀ y, 0 < w y) (hw1 : ∑ y, w y=1)
    (hf : ∀ i, ∑ x, p x*f x i=0) (hv : ∀ i, ∑ y, w y*v y i=0) :
    (∃ θ : ℝ, 0 < θ ∧ ∃ Q : X → Y → ℝ,
      (∀ x y, 0 ≤ Q x y) ∧ (∀ x, ∑ y, Q x y=1) ∧
      (∀ y, ∑ x, p x*Q x y=w y) ∧ (∀ y i, ∑ x, p x*Q x y*f x i=w y*(θ*v y i))) ↔
    (∀ y, ∃ g : X → ℝ, ∀ i, ∑ x, p x*g x*f x i=v y i) := by
  constructor
  · rintro ⟨θ,hθ,Q,hQ,hrow,hm,hv'⟩ y
    refine ⟨fun x => Q x y/(w y*θ),?_⟩
    intro i
    calc
      _ = (∑ x, p x*Q x y*f x i)/(w y*θ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [hv' y i]; field_simp [ne_of_gt hθ,ne_of_gt (hw y)] <;> ring
  · intro h
    classical
    choose g hg using h
    obtain ⟨k,hk1,hk2,hk3⟩ := centered_witnesses p w f v g hp1 hw1 hf hv hg
    obtain ⟨θ,hθ,hn⟩ := positive_signal k
    exact ⟨θ,hθ,perturb w k θ,perturb_feasible p w f v k θ hp1 (fun y => le_of_lt (hw y)) hw1 hf hk1 hk2 hk3 hn⟩

end RC108Feasibility
