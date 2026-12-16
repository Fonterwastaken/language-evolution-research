import Formal.Horizon
import Formal.Channel

set_option autoImplicit false
open scoped BigOperators
namespace RC107Spectral

-- Uniform-sign correlated-noise posterior resampling has the distribution
-- of two independent copies of the error, acting by multiplication. This
-- theorem works on any finite group and any real multiplicative character
-- with inverse character equal to itself (as on the sign cube).
noncomputable def noiseAction {G : Type*} [Group G] [Fintype G]
    (w f : G → ℝ) (x : G) : ℝ := ∑ u, ∑ v, w u*w v*f (x*u*v⁻¹)

theorem noise_character {G : Type*} [Group G] [Fintype G] (w χ : G → ℝ)
    (hm : ∀ a b, χ (a*b)=χ a*χ b) (hi : ∀ a, χ a⁻¹=χ a) (x : G) :
    noiseAction w χ x = χ x*(∑ u, w u*χ u)^2 := by
  unfold noiseAction
  calc
    _ = ∑ u, ∑ v, (χ x*(w u*χ u))*(w v*χ v) := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      rw [hm,hm,hi]
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring

-- Actual mixture over masks, including masks that annihilate the character.
noncomputable def maskAction {M G : Type*} [Fintype M] [Group G] [Fintype G]
    (q : M → ℝ) (w : M → G → ℝ) (seen : M → Bool) (f : G → ℝ) (x : G) : ℝ :=
  ∑ m, q m*(if seen m then noiseAction (w m) f x else 0)

theorem mask_character {M G : Type*} [Fintype M] [Group G] [Fintype G]
    (q : M → ℝ) (w : M → G → ℝ) (seen : M → Bool) (χ : G → ℝ)
    (hm : ∀ a b, χ (a*b)=χ a*χ b) (hi : ∀ a, χ a⁻¹=χ a) (x : G) :
    maskAction q w seen χ x = χ x*(∑ m, if seen m then q m*(∑ u, w m u*χ u)^2 else 0) := by
  unfold maskAction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs with h
  · rw [noise_character (w m) χ hm hi]; ring
  · ring

-- General eigenfunction propagation under a finite row kernel.
noncomputable def action {H : Type*} [Fintype H] (K : H → H → ℝ) (f : H → ℝ) (x : H) : ℝ := ∑ y, K x y*f y
noncomputable def iterate {H : Type*} [Fintype H] (K : H → H → ℝ) : ℕ → (H → ℝ) → H → ℝ
  | 0,f => f
  | n+1,f => action K (iterate K n f)

theorem eigen_iterate {H : Type*} [Fintype H] (K : H → H → ℝ) (f : H → ℝ) (l : ℝ)
    (h : ∀ x, action K f x=l*f x) (n : ℕ) (x : H) : iterate K n f x=l^n*f x := by
  induction n generalizing x with
  | zero => simp [iterate]
  | succ n ih =>
    simp only [iterate,action,ih,pow_succ]
    calc
      (∑ y, K x y*(l^n*f y)) = l^n*(∑ y, K x y*f y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by change l^n*action K f x = _; rw [h]; ring

-- A two-class powered-posterior orbit is strictly interior, so the former
-- denominator assumption in the sign theorem is automatic for positive odds.
theorem orbit_interior (a L s : ℝ) (ha : 0 < a) (hL : 0 < L) (hs : 0 < s) :
    0 < RC98.orbitU a L s ∧ RC98.orbitU a L s < 1 ∧
    0 < RC98.orbitV a L s ∧ RC98.orbitV a L s < 1 := by
  have h1 : 0 < 1/(L+1) := by positivity
  have h2 : 1/(L+1) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have h3 : 0 < a*s/(a*s+1) := by positivity
  have h4 : a*s/(a*s+1) < 1 := (div_lt_iff₀ (by positivity)).mpr (by ring_nf; linarith)
  have h5 : 0 < a/(a+s) := by positivity
  have h6 : a/(a+s) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  unfold RC98.orbitU RC98.orbitV
  refine ⟨add_pos (mul_pos (sub_pos.mpr h2) h3) (mul_pos h1 h5),?_,add_pos (mul_pos h1 h3) (mul_pos (sub_pos.mpr h2) h5),?_⟩
  · have h7 := mul_lt_mul_of_pos_left h4 (sub_pos.mpr h2)
    have h8 := mul_lt_mul_of_pos_left h6 h1
    linarith
  · have h7 := mul_lt_mul_of_pos_left h4 h1
    have h8 := mul_lt_mul_of_pos_left h6 (sub_pos.mpr h2)
    linarith

theorem orbit_sign_unconditional (a L s : ℝ) (ha : 1 < a) (hL : 1 < L) (hs : 1 < s) :
    (a/(a+1) < RC98.binaryStationary (RC98.orbitU a L s) (RC98.orbitV a L s) ↔ s < L) ∧
    (RC98.binaryStationary (RC98.orbitU a L s) (RC98.orbitV a L s) < a/(a+1) ↔ L < s) := by
  have h := orbit_interior a L s (by linarith) (by linarith) (by linarith)
  exact RC98.orbit_sign a L s ha hL hs (by linarith [h.2.1,h.2.2.1])

end RC107Spectral
