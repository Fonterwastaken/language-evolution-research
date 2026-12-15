import Formal.Channel

set_option autoImplicit false
open scoped BigOperators
namespace RC103

-- A soft truth label b(x) in [0,1] also includes deterministic truth labels.
noncomputable def trueMass {X Y : Type*} [Fintype X]
    (μ : X → ℝ) (Q : X → Y → ℝ) (b : X → ℝ) (y : Y) : ℝ :=
  ∑ x, μ x * Q x y * b x
noncomputable def falseMass {X Y : Type*} [Fintype X]
    (μ : X → ℝ) (Q : X → Y → ℝ) (b : X → ℝ) (y : Y) : ℝ :=
  ∑ x, μ x * Q x y * (1-b x)
noncomputable def labelledTV {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (Q : X → Y → ℝ) (b d : X → ℝ) : ℝ :=
  (∑ y, (|trueMass μ Q b y - trueMass μ Q d y| +
          |falseMass μ Q b y - falseMass μ Q d y|))/2

theorem trueMass_order {X Y : Type*} [Fintype X]
    (μ : X → ℝ) (Q : X → Y → ℝ) (b d : X → ℝ) (y : Y)
    (hμ : ∀ x, 0 ≤ μ x) (hQ : ∀ x y, 0 ≤ Q x y) (hbd : ∀ x, b x ≤ d x) :
    trueMass μ Q b y ≤ trueMass μ Q d y := by
  unfold trueMass
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hbd x) (mul_nonneg (hμ x) (hQ x y)))

theorem complement_mass {X Y : Type*} [Fintype X]
    (μ : X → ℝ) (Q : X → Y → ℝ) (b : X → ℝ) (y : Y) :
    falseMass μ Q b y = (∑ x, μ x * Q x y) - trueMass μ Q b y := by
  unfold falseMass trueMass
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]

theorem labelledTV_nested {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (Q : X → Y → ℝ) (b d : X → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hQ : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, Q x y = 1) (hbd : ∀ x, b x ≤ d x) :
    labelledTV μ Q b d = ∑ x, μ x*(d x-b x) := by
  unfold labelledTV
  have hy (y : Y) : |trueMass μ Q b y - trueMass μ Q d y| +
      |falseMass μ Q b y - falseMass μ Q d y| = 2*(trueMass μ Q d y - trueMass μ Q b y) := by
    have ht := trueMass_order μ Q b d y hμ hQ hbd
    rw [abs_of_nonpos (sub_nonpos.mpr ht), complement_mass μ Q b y, complement_mass μ Q d y]
    have he : (∑ x, μ x*Q x y)-trueMass μ Q b y - ((∑ x, μ x*Q x y)-trueMass μ Q d y) = trueMass μ Q d y-trueMass μ Q b y := by ring
    rw [he, abs_of_nonneg (sub_nonneg.mpr ht)]
    ring
  simp only [hy, ← Finset.mul_sum]
  have hm (y : Y) : trueMass μ Q d y - trueMass μ Q b y = ∑ x, μ x*Q x y*(d x-b x) := by
    unfold trueMass
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [show (2*(∑ y, (trueMass μ Q d y - trueMass μ Q b y)))/2 = (∑ y, (trueMass μ Q d y - trueMass μ Q b y)) by ring]
  simp only [hm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  calc
    (∑ y, μ x * Q x y * (d x-b x)) = ∑ y, (μ x*(d x-b x))*Q x y := by
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by rw [← Finset.mul_sum, hrow, mul_one]

-- Equal base rates plus entailment force equality on every positive-mass scene.
theorem equal_frequency_nested {X : Type*} [Fintype X]
    (μ b d : X → ℝ) (hμ : ∀ x, 0 < μ x) (hbd : ∀ x, b x ≤ d x)
    (he : ∑ x, μ x*b x = ∑ x, μ x*d x) : b = d := by
  classical
  have hz : ∑ x, μ x*(d x-b x) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, he, sub_self]
  funext x
  apply le_antisymm (hbd x)
  have hs : μ x*(d x-b x) ≤ ∑ j, μ j*(d j-b j) := by
    apply Finset.single_le_sum (f := fun j => μ j*(d j-b j))
    · intro j _
      exact mul_nonneg (le_of_lt (hμ j)) (sub_nonneg.mpr (hbd j))
    · exact Finset.mem_univ x
  rw [hz] at hs
  by_contra! h
  exact (not_lt_of_ge hs) (mul_pos (hμ x) (sub_pos.mpr h))

-- Posterior category sufficiency: a finite likelihood with constant posterior
-- inside each category can be reconstructed by category-specific randomization.
noncomputable def categoryMass {Y C : Type*} [Fintype Y] [DecidableEq C]
    (w : Y → ℝ) (cat : Y → C) (c : C) : ℝ :=
  ∑ y, if cat y = c then w y else 0
noncomputable def coarseChannel {H Y C : Type*} [Fintype Y] [DecidableEq C]
    (Q : H → Y → ℝ) (cat : Y → C) (h : H) (c : C) : ℝ :=
  ∑ y, if cat y = c then Q h y else 0
noncomputable def resample {Y C : Type*} [Fintype Y] [DecidableEq C]
    (w : Y → ℝ) (cat : Y → C) (c : C) (y : Y) : ℝ :=
  if cat y = c then w y / categoryMass w cat c else 0

theorem category_joint {H Y C : Type*} [Fintype Y] [DecidableEq C]
    (π : H → ℝ) (Q : H → Y → ℝ) (w : Y → ℝ) (cat : Y → C) (P : C → H → ℝ)
    (hj : ∀ h y, π h*Q h y = w y*P (cat y) h) (h : H) (c : C) :
    π h*coarseChannel Q cat h c = categoryMass w cat c*P c h := by
  unfold coarseChannel categoryMass
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases he : cat y = c
  · simpa only [he, if_pos] using hj h y
  · simp [he]

theorem resample_nonnegative {Y C : Type*} [Fintype Y] [DecidableEq C]
    (w : Y → ℝ) (cat : Y → C) (hw : ∀ y, 0 ≤ w y)
    (hc : ∀ c, 0 < categoryMass w cat c) (c : C) (y : Y) : 0 ≤ resample w cat c y := by
  unfold resample
  split_ifs
  · exact div_nonneg (hw y) (le_of_lt (hc c))
  · exact le_rfl

theorem resample_normalized {Y C : Type*} [Fintype Y] [DecidableEq C]
    (w : Y → ℝ) (cat : Y → C) (hc : ∀ c, 0 < categoryMass w cat c) (c : C) :
    ∑ y, resample w cat c y = 1 := by
  unfold resample
  calc
    _ = ∑ y, (if cat y = c then w y else 0)/categoryMass w cat c := by
      apply Finset.sum_congr rfl
      intro y _
      split_ifs <;> simp
    _ = _ := by rw [← Finset.sum_div]; exact div_self (ne_of_gt (hc c))

theorem category_reconstruct {H Y C : Type*} [Fintype Y] [Fintype C] [DecidableEq C]
    (π : H → ℝ) (Q : H → Y → ℝ) (w : Y → ℝ) (cat : Y → C) (P : C → H → ℝ)
    (hp : ∀ h, 0 < π h) (hc : ∀ c, 0 < categoryMass w cat c)
    (hj : ∀ h y, π h*Q h y = w y*P (cat y) h) (h : H) (y : Y) :
    (∑ c, coarseChannel Q cat h c*resample w cat c y) = Q h y := by
  apply (mul_left_cancel₀ (ne_of_gt (hp h)))
  rw [Finset.mul_sum, hj]
  calc
    _ = ∑ c, if cat y = c then w y*P c h else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← mul_assoc, category_joint π Q w cat P hj h c]
      unfold resample
      by_cases he : cat y = c
      · rw [if_pos he, if_pos he]
        field_simp [ne_of_gt (hc c)] <;> ring
      · simp [he]
    _ = _ := by simp

end RC103
