import Mathlib

set_option autoImplicit false
open scoped BigOperators
namespace RC98

-- Equal-prior Bayes risk on a finite observation space.
noncomputable def bayesRisk {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x, min (p x) (q x)) / 2

theorem bayesRisk_eq_half_of_equal {X : Type*} [Fintype X]
    (p : X → ℝ) (hp : ∑ x, p x = 1) : bayesRisk p p = 1/2 := by
  unfold bayesRisk
  simpa only [min_self, hp]

theorem bayesRisk_lower_on_agreement {X : Type*} [Fintype X]
    (p q : X → ℝ) (S : Finset X)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (heq : ∀ x ∈ S, p x = q x) :
    (∑ x ∈ S, p x) / 2 ≤ bayesRisk p q := by
  classical
  have he : (∑ x ∈ S, p x) = ∑ x ∈ S, min (p x) (q x) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← heq x hx, min_self]
  unfold bayesRisk
  rw [he]
  have hs : (∑ x ∈ S, min (p x) (q x)) ≤ ∑ x, min (p x) (q x) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    intro x _ _
    exact le_min (hp x) (hq x)
  linarith

-- Pointwise Hellinger upper bound, given the nonnegative square root.
theorem min_le_root (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hs : z*z = x*y) : min x y ≤ z := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    by_contra! hbad
    have h₁ : 0 < (x-z)*(x+z) := mul_pos (sub_pos.mpr hbad) (by linarith)
    have h₂ : x*x ≤ x*y := mul_le_mul_of_nonneg_left h hx
    nlinarith only [h₁, h₂, hs]
  · rw [min_eq_right h]
    by_contra! hbad
    have h₁ : 0 < (y-z)*(y+z) := mul_pos (sub_pos.mpr hbad) (by linarith)
    have h₂ : y*y ≤ y*x := mul_le_mul_of_nonneg_left h hy
    nlinarith only [h₁, h₂, hs]

theorem bayesRisk_affinity_bound {X : Type*} [Fintype X]
    (p q z : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hz : ∀ x, 0 ≤ z x) (hs : ∀ x, z x*z x = p x*q x) :
    bayesRisk p q ≤ (∑ x, z x)/2 := by
  unfold bayesRisk
  have h : (∑ x, min (p x) (q x)) ≤ ∑ x, z x :=
    Finset.sum_le_sum (fun x _ => min_le_root (p x) (q x) (z x) (hp x) (hq x) (hz x) (hs x))
  linarith

-- The exact single-trial four-outcome experiment (agreement/disagreement × label).
noncomputable def cueP (d A : ℝ) : Fin 4 → ℝ :=
  ![(1-d)*A, (1-d)*(1-A), d*A, d*(1-A)]
noncomputable def cueQ (d A : ℝ) : Fin 4 → ℝ :=
  ![(1-d)*A, (1-d)*(1-A), d*(1-A), d*A]

theorem cueP_normalized (d A : ℝ) : ∑ x, cueP d A x = 1 := by
  simp [Fin.sum_univ_succ, cueP] <;> ring

theorem cueQ_normalized (d A : ℝ) : ∑ x, cueQ d A x = 1 := by
  simp [Fin.sum_univ_succ, cueQ] <;> ring

theorem cue_single_risk (d A : ℝ) (hd : 0 ≤ d) (hA : 1/2 ≤ A) :
    bayesRisk (cueP d A) (cueQ d A) = (1-d)/2 + d*(1-A) := by
  have hh : d*(1-A) ≤ d*A := mul_le_mul_of_nonneg_left (by linarith) hd
  simp [bayesRisk, Fin.sum_univ_succ, cueP, cueQ, min_eq_right hh, min_eq_left hh] <;> ring

-- Independent trials; the collapsed agreement/disagreement mixture is a
-- recursively defined expectation, with the conditional risk supplied by e.
noncomputable def mixedRisk (d : ℝ) (e : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => e k
  | n+1, k => (1-d)*mixedRisk d e n k + d*mixedRisk d e n (k+1)

theorem mixedRisk_nonneg (d : ℝ) (e : ℕ → ℝ)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (he : ∀ k, 0 ≤ e k) (n k : ℕ) :
    0 ≤ mixedRisk d e n k := by
  induction n generalizing k with
  | zero => exact he k
  | succ n ih =>
    simp only [mixedRisk]
    exact add_nonneg (mul_nonneg (by linarith) (ih k)) (mul_nonneg hd (ih (k+1)))

theorem mixedRisk_lower (d : ℝ) (e : ℕ → ℝ)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (he : ∀ k, 0 ≤ e k) (n : ℕ) :
    (1-d)^n * e 0 ≤ mixedRisk d e n 0 := by
  induction n with
  | zero => simp [mixedRisk]
  | succ n ih =>
    simp only [mixedRisk, pow_succ]
    have ha := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1-d by linarith)
    have hb := mul_nonneg hd (mixedRisk_nonneg d e hd hd1 he n 1)
    calc
      (1-d)^n*(1-d)*e 0 = (1-d)*((1-d)^n*e 0) := by ring
      _ ≤ (1-d)*mixedRisk d e n 0 := ha
      _ ≤ _ := by linarith

theorem mixedRisk_step_order (d : ℝ) (e : ℕ → ℝ)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (he : ∀ k, e (k+1) ≤ e k) (n k : ℕ) :
    mixedRisk d e n (k+1) ≤ mixedRisk d e n k := by
  induction n generalizing k with
  | zero => exact he k
  | succ n ih =>
    simp only [mixedRisk]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih k) (by linarith))
      (mul_le_mul_of_nonneg_left (ih (k+1)) hd)

theorem mixedRisk_monotone_distance (d₁ d₂ : ℝ) (e : ℕ → ℝ)
    (h₁ : 0 ≤ d₁) (h₂ : d₂ ≤ 1) (h₁₂ : d₁ ≤ d₂)
    (he : ∀ k, e (k+1) ≤ e k) (n k : ℕ) :
    mixedRisk d₂ e n k ≤ mixedRisk d₁ e n k := by
  have hd₂ : 0 ≤ d₂ := le_trans h₁ h₁₂
  have hd₁ : d₁ ≤ 1 := le_trans h₁₂ h₂
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [mixedRisk]
    have ha := mul_le_mul_of_nonneg_left (ih k) (show 0 ≤ 1-d₂ by linarith)
    have hb := mul_le_mul_of_nonneg_left (ih (k+1)) hd₂
    have hc := mixedRisk_step_order d₁ e h₁ hd₁ he n k
    have hm := mul_nonneg (sub_nonneg.mpr h₁₂) (sub_nonneg.mpr hc)
    nlinarith only [ha, hb, hm]

-- Strictness already follows from the strict first informative trial.
theorem mixedRisk_strict_interior (d₁ d₂ : ℝ) (e : ℕ → ℝ)
    (h₁ : 0 ≤ d₁) (h₂ : d₂ < 1) (h₁₂ : d₁ < d₂)
    (he : ∀ k, e (k+1) ≤ e k) (hstrict : e 1 < e 0) (n : ℕ) :
    mixedRisk d₂ e (n+1) 0 < mixedRisk d₁ e (n+1) 0 := by
  have hd₂ : 0 ≤ d₂ := le_trans h₁ (le_of_lt h₁₂)
  have hd₁ : d₁ ≤ 1 := by linarith
  induction n with
  | zero =>
    simp only [mixedRisk]
    have hp := mul_pos (sub_pos.mpr h₁₂) (sub_pos.mpr hstrict)
    nlinarith only [hp]
  | succ n ih =>
    -- Use a positive coefficient on the strict first branch, and weak
    -- monotonicity on the second branch.
    have ha := mul_lt_mul_of_pos_left ih (show 0 < 1-d₂ by linarith)
    have hb := mul_le_mul_of_nonneg_left
      (mixedRisk_monotone_distance d₁ d₂ e h₁ (le_of_lt h₂) (le_of_lt h₁₂) he (n+1) 1) hd₂
    have hc := mixedRisk_step_order d₁ e h₁ hd₁ he (n+1) 0
    have hm := mul_nonneg (sub_nonneg.mpr (le_of_lt h₁₂)) (sub_nonneg.mpr hc)
    -- The following expansion uses the outer recursion once only.
    change (1-d₂)*mixedRisk d₂ e (n+1) 0 + d₂*mixedRisk d₂ e (n+1) 1 <
      (1-d₁)*mixedRisk d₁ e (n+1) 0 + d₁*mixedRisk d₁ e (n+1) 1
    nlinarith only [ha, hb, hm]

theorem mixedRisk_strict_distance (d₁ d₂ : ℝ) (e : ℕ → ℝ)
    (h₁ : 0 ≤ d₁) (h₂ : d₂ ≤ 1) (h₁₂ : d₁ < d₂)
    (he : ∀ k, e (k+1) ≤ e k) (hstrict : e 1 < e 0) (n : ℕ) :
    mixedRisk d₂ e (n+1) 0 < mixedRisk d₁ e (n+1) 0 := by
  let d := (d₁+d₂)/2
  have ha : d₁ < d := by dsimp [d]; linarith
  have hb : d ≤ d₂ := by dsimp [d]; linarith
  have hc : d < 1 := by dsimp [d]; linarith
  exact lt_of_le_of_lt (mixedRisk_monotone_distance d d₂ e (le_trans h₁ (le_of_lt ha)) h₂ hb he (n+1) 0)
    (mixedRisk_strict_interior d₁ d e h₁ hc ha he hstrict n)

theorem mixedRisk_geometric_upper (d b : ℝ) (e : ℕ → ℝ)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (he : ∀ k, e k ≤ b^k/2) (n k : ℕ) :
    mixedRisk d e n k ≤ b^k * (1-d+d*b)^n / 2 := by
  induction n generalizing k with
  | zero => simpa [mixedRisk] using he k
  | succ n ih =>
    simp only [mixedRisk, pow_succ]
    have ha := mul_le_mul_of_nonneg_left (ih k) (show 0 ≤ 1-d by linarith)
    have hb := mul_le_mul_of_nonneg_left (ih (k+1)) hd
    calc
      _ ≤ (1-d)*(b^k*(1-d+d*b)^n/2) + d*(b^(k+1)*(1-d+d*b)^n/2) := add_le_add ha hb
      _ = _ := by rw [pow_succ b k]; ring

-- Conditional Jensen inequality for the absolute value in a finite cue cell.
theorem finite_abs_mean_bound {X : Type*} [Fintype X] (p f : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) :
    |∑ x, p x*f x| ≤ ∑ x, p x*|f x| := by
  classical
  apply abs_le.mpr
  constructor
  · have h : (∑ x, -(p x*|f x|)) ≤ ∑ x, p x*f x := by
      apply Finset.sum_le_sum
      intro x _
      have hx := mul_le_mul_of_nonneg_left (neg_abs_le (f x)) (hp x)
      nlinarith only [hx]
    simpa only [Finset.sum_neg_distrib] using h
  · apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (le_abs_self (f x)) (hp x)

end RC98
