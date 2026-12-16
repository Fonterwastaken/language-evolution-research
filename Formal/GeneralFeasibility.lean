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
  have hx : |k y x| ≤ ∑ z, |k y z| := Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  have hy : (∑ z, |k y z|) ≤ M := Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ y)
  have hk := le_trans hx hy
  have hn := neg_abs_le (k y x)
  have hle : -(1+M) ≤ k y x := by linarith
  have hh' : -1 ≤ k y x/(1+M) := by
    apply (le_div_iff₀ h1).mpr
    linarith
  have he : 1/(1+M)*k y x=k y x/(1+M) := by ring
  rw [he]
  linarith

end RC108Feasibility
