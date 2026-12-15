import Formal.Channel

set_option autoImplicit false
open scoped BigOperators
namespace RC103

-- A finite paradigm with two categorical cells; π is its joint prior.
noncomputable def massX {X Y : Type*} [Fintype Y]
    (π : X → Y → ℝ) (x : X) : ℝ := ∑ y, π x y
noncomputable def massY {X Y : Type*} [Fintype X]
    (π : X → Y → ℝ) (y : Y) : ℝ := ∑ x, π x y
noncomputable def condY {X Y : Type*} [Fintype X]
    (π : X → Y → ℝ) (f : X → ℝ) (y : Y) : ℝ :=
  (∑ x, π x y * f x) / massY π y
noncomputable def average {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → Y → ℝ) (f : X → ℝ) : ℝ := ∑ x, ∑ y, π x y * f x
noncomputable def variance {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → Y → ℝ) (f : X → ℝ) : ℝ := ∑ x, ∑ y, π x y * (f x)^2
noncomputable def predictableVariance {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → Y → ℝ) (f : X → ℝ) : ℝ := ∑ y, massY π y * (condY π f y)^2

-- p,q are marginal inclusions; c is joint inclusion. The four terms
-- are the posterior means after both, X only, Y only, neither are seen.
noncomputable def paradigmAction {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → Y → ℝ) (f : X → ℝ) (p q c : ℝ) (x : X) (y : Y) : ℝ :=
  c*f x + (p-c)*f x + (q-c)*condY π f y + (1-p-q+c)*average π f

theorem schedule_probabilities (p q c : ℝ) (hc : 0 ≤ c) (hp : c ≤ p)
    (hq : c ≤ q) (hn : p+q-1 ≤ c) :
    0 ≤ c ∧ 0 ≤ p-c ∧ 0 ≤ q-c ∧ 0 ≤ 1-p-q+c ∧
    c+(p-c)+(q-c)+(1-p-q+c)=1 := by
  exact ⟨hc, sub_nonneg.mpr hp, sub_nonneg.mpr hq, by linarith, by ring⟩

theorem condY_joint {X Y : Type*} [Fintype X]
    (π : X → Y → ℝ) (f : X → ℝ) (y : Y) (hy : 0 < massY π y) :
    massY π y * condY π f y = ∑ x, π x y * f x := by
  unfold condY
  field_simp [ne_of_gt hy]

theorem condY_normalized {X Y : Type*} [Fintype X]
    (π : X → Y → ℝ) (y : Y) (hy : 0 < massY π y) :
    ∑ x, π x y / massY π y = 1 := by
  rw [← Finset.sum_div]
  change massY π y / massY π y = 1
  exact div_self (ne_of_gt hy)

theorem condY_cross_moment {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → Y → ℝ) (f : X → ℝ) (hy : ∀ y, 0 < massY π y) :
    (∑ x, ∑ y, π x y * f x * condY π f y) = predictableVariance π f := by
  unfold predictableVariance
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.sum_mul, ← condY_joint π f y (hy y)]
  ring

theorem predictableVariance_bounds {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → Y → ℝ) (f : X → ℝ) (hp : ∀ x y, 0 ≤ π x y)
    (hy : ∀ y, 0 < massY π y) :
    0 ≤ predictableVariance π f ∧ predictableVariance π f ≤ variance π f := by
  constructor
  · unfold predictableVariance
    exact Finset.sum_nonneg (fun y _ => mul_nonneg (le_of_lt (hy y)) (sq_nonneg _))
  · unfold predictableVariance variance
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro y _
    have he := RC102.weighted_variance_mass (fun x => π x y) f (massY π y) (condY π f y) rfl (condY_joint π f y (hy y)).symm
    have hn : 0 ≤ ∑ x, π x y * (f x - condY π f y)^2 :=
      Finset.sum_nonneg (fun x _ => mul_nonneg (hp x y) (sq_nonneg _))
    rw [he] at hn
    linarith

-- This is the stationary one-step cross moment of a centered feature f(X):
-- observing X (alone or jointly) reveals it; observing Y imputes it.
theorem retention_identity {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → Y → ℝ) (f : X → ℝ) (p q c : ℝ)
    (hy : ∀ y, 0 < massY π y) (hf : average π f = 0) :
    (∑ x, ∑ y, π x y * f x * paradigmAction π f p q c x y) =
      p*variance π f + (q-c)*predictableVariance π f := by
  calc
    _ = ∑ x, ∑ y, (p*(π x y*(f x)^2) + (q-c)*(π x y*f x*condY π f y)) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp only [paradigmAction, hf, mul_zero, add_zero]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, variance, condY_cross_moment π f hy]

-- Normalized correlation is p+(q-c)η². A threshold is feasible exactly
-- when η² reaches this value (for q>c and nonzero feature variance).
theorem generalization_threshold (p q c v e r : ℝ) (hv : 0 < v) (hq : c < q) :
    r ≤ (p*v+(q-c)*e)/v ↔ (r-p)/(q-c) ≤ e/v := by
  rw [le_div_iff₀ hv, div_le_iff₀ (sub_pos.mpr hq)]
  have he : e/v*(q-c) = ((q-c)*e)/v := by ring
  rw [he, le_div_iff₀ hv]
  constructor <;> intro h <;> nlinarith only [h]

theorem matched_exposure_retention (p q c d v e : ℝ) (hcd : c ≤ d)
    (hv : 0 < v) (he : 0 ≤ e) :
    (p*v+(q-d)*e)/v ≤ (p*v+(q-c)*e)/v := by
  apply div_le_div_of_nonneg_right _ (le_of_lt hv)
  have hh := mul_nonneg (sub_nonneg.mpr hcd) he
  nlinarith only [hh]

-- For fair binary signs with correlation ρ, the centered linear part
-- acts on coefficients of X,Y as below; interaction has eigenvalue c.
noncomputable def binaryAction (p c ρ : ℝ) (a b : ℝ) : ℝ × ℝ :=
  (p*a+(p-c)*ρ*b, (p-c)*ρ*a+p*b)

theorem binary_shared_eigen (p c ρ : ℝ) :
    binaryAction p c ρ 1 1 = (p+(p-c)*ρ,p+(p-c)*ρ) := by
  unfold binaryAction
  congr 1 <;> ring

theorem binary_difference_eigen (p c ρ : ℝ) :
    binaryAction p c ρ 1 (-1) = (p-(p-c)*ρ,-(p-(p-c)*ρ)) := by
  unfold binaryAction
  congr 1 <;> ring

theorem shared_mode_schedule_order (p c d ρ : ℝ) (hcd : c < d) (hρ : 0 < ρ) :
    p+(p-d)*ρ < p+(p-c)*ρ := by
  have h := mul_pos (sub_pos.mpr hcd) hρ
  nlinarith only [h]

end RC103
