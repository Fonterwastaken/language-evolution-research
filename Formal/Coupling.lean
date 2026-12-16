import Formal.ReviewClosure

set_option autoImplicit false
open scoped BigOperators
namespace RC105

-- A posterior joint law of two Boolean labels, written in unnormalized masses.
noncomputable def jointMass (w a b t : ℝ) (i : Fin 4) : ℝ :=
  ![w-a-b+t,b-t,a-t,t] i

theorem joint_frechet (w a b t : ℝ) :
    (∀ i, 0 ≤ jointMass w a b t i) ↔
    max 0 (a+b-w) ≤ t ∧ t ≤ min a b := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [jointMass] at h0 h1 h2 h3
    exact ⟨max_le h3 (by linarith), le_min (by linarith) (by linarith)⟩
  · intro h i
    have h0 := (max_le_iff.mp h.1).1
    have h1 := (max_le_iff.mp h.1).2
    have h2 := (le_min_iff.mp h.2).1
    have h3 := (le_min_iff.mp h.2).2
    fin_cases i <;> simp [jointMass] <;> linarith

theorem joint_mass_sum (w a b t : ℝ) : ∑ i, jointMass w a b t i = w := by
  simp [jointMass, Fin.sum_univ_succ] <;> ring

theorem joint_mass_marginals (w a b t : ℝ) :
    jointMass w a b t 2 + jointMass w a b t 3 = a ∧
    jointMass w a b t 1 + jointMass w a b t 3 = b := by
  constructor <;> simp [jointMass] <;> ring

-- All intermediate sums of independent closed intervals are feasible, including degenerate intervals.
theorem interval_sum_iff {Y : Type*} [Fintype Y] (l u : Y → ℝ) (J : ℝ)
    (hlu : ∀ y, l y ≤ u y) :
    (∃ t : Y → ℝ, (∀ y, l y ≤ t y ∧ t y ≤ u y) ∧ (∑ y, t y) = J) ↔
    (∑ y, l y) ≤ J ∧ J ≤ ∑ y, u y := by
  constructor
  · rintro ⟨t, ht, hs⟩
    rw [← hs]
    exact ⟨Finset.sum_le_sum (fun y _ => (ht y).1), Finset.sum_le_sum (fun y _ => (ht y).2)⟩
  · intro h
    by_cases he : (∑ y, u y) = ∑ y, l y
    · refine ⟨l, fun y => ⟨le_rfl, hlu y⟩, ?_⟩
      linarith [h.1, h.2]
    · have hpos : 0 < (∑ y, u y)-(∑ y, l y) := by
        have hs : (∑ y, l y) ≤ ∑ y, u y := Finset.sum_le_sum (fun y _ => hlu y)
        exact sub_pos.mpr (lt_of_le_of_ne hs (Ne.symm he))
      let α := (J-(∑ y, l y))/((∑ y, u y)-(∑ y, l y))
      have ha0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr h.1) (le_of_lt hpos)
      have ha1 : α ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith [h.2])
      refine ⟨fun y => l y+α*(u y-l y), ?_, ?_⟩
      · intro y
        constructor
        · change l y ≤ l y+α*(u y-l y)
          exact le_add_of_nonneg_right (mul_nonneg ha0 (sub_nonneg.mpr (hlu y)))
        · change l y+α*(u y-l y) ≤ u y
          have hh := mul_le_mul_of_nonneg_right ha1 (sub_nonneg.mpr (hlu y))
          calc
            _ ≤ l y+1*(u y-l y) := add_le_add_left hh _
            _ = u y := by ring
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        dsimp [α]
        field_simp [ne_of_gt hpos] <;> ring

-- Necessary and sufficient feasibility of the joint posterior masses.
theorem joint_posterior_iff {Y : Type*} [Fintype Y] (w a b : Y → ℝ) (J : ℝ)
    (ha : ∀ y, 0 ≤ a y ∧ a y ≤ w y) (hb : ∀ y, 0 ≤ b y ∧ b y ≤ w y) :
    (∃ t : Y → ℝ, (∀ y i, 0 ≤ jointMass (w y) (a y) (b y) (t y) i) ∧ (∑ y, t y) = J) ↔
    (∑ y, max 0 (a y+b y-w y)) ≤ J ∧ J ≤ ∑ y, min (a y) (b y) := by
  have h (y : Y) : max 0 (a y+b y-w y) ≤ min (a y) (b y) := by
    apply max_le
    · exact le_min (ha y).1 (hb y).1
    · exact le_min (by linarith [(hb y).2]) (by linarith [(ha y).2])
  rw [← interval_sum_iff _ _ J h]
  constructor <;> rintro ⟨t, ht, hs⟩
  · exact ⟨t, fun y => (joint_frechet _ _ _ _).mp (ht y), hs⟩
  · exact ⟨t, fun y => (joint_frechet _ _ _ _).mpr (ht y), hs⟩

-- Summing the realized masses yields exactly the specified prior on the two labels.
theorem joint_prior_columns {Y : Type*} [Fintype Y] (w a b t : Y → ℝ)
    (i : Fin 4) :
    (∑ y, jointMass (w y) (a y) (b y) (t y) i) =
      jointMass (∑ y, w y) (∑ y, a y) (∑ y, b y) (∑ y, t y) i := by
  fin_cases i <;> simp [jointMass, Finset.sum_add_distrib, Finset.sum_sub_distrib]

-- Closed-form overlap interval when both known-label experiments are fair BSCs.
-- Here s = θ1+θ2, g = |θ1−θ2| and z = min(θ1,θ2), so s−g=2z.
theorem bsc_interval (s g z r d : ℝ) (hz : 0 < z) (hs : s-g=2*z) :
    ((1-d)*s+d*g ≤ 1+r ∧ 1+r ≤ 2-((1-d)*g+d*s)) ↔
    (s-1-r)/(2*z) ≤ d ∧ d ≤ (1-r-g)/(2*z) := by
  constructor
  · intro h
    constructor
    · apply (div_le_iff₀ (by linarith : 0 < 2*z)).mpr
      nlinarith [h.1, congrArg (fun x : ℝ => d*x) hs]
    · apply (le_div_iff₀ (by linarith : 0 < 2*z)).mpr
      nlinarith [h.2, congrArg (fun x : ℝ => d*x) hs]
  · intro h
    have h1 := (div_le_iff₀ (by linarith : 0 < 2*z)).mp h.1
    have h2 := (le_div_iff₀ (by linarith : 0 < 2*z)).mp h.2
    constructor <;> nlinarith [congrArg (fun x : ℝ => d*x) hs]

-- The two posterior-collision coefficients are ordered; endpoints need separate treatment at s=2.
theorem collision_coeff_order (s g : ℝ) (hg : 0 ≤ g) (hsg : g ≤ s)
    (hs : s < 2) (hball : s^2+g^2 ≤ 4) :
    g^2/(8-2*s^2) ≤ s^2/(8-2*g^2) := by
  have hs0 : 0 < 8-2*s^2 := by nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < 2+s by linarith)]
  have hg0 : 0 < 8-2*g^2 := by nlinarith [mul_pos (show 0 < 2-g by linarith) (show 0 < 2+g by linarith)]
  apply (div_le_div_iff₀ hs0 hg0).mpr
  have hdiff : 0 ≤ s^2-g^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hsg) (show 0 ≤ s+g by linarith)]
  have hh := mul_nonneg hdiff (show 0 ≤ 4-(s^2+g^2) by linarith)
  nlinarith only [hh]

end RC105
