import Formal.Review
import Formal.Identification
import Formal.Paradigm

set_option autoImplicit false
open scoped BigOperators
namespace RC104

-- A full observation dominates every common stochastic garbling for binary testing.
theorem risk_garble {X Y : Type*} [Fintype X] [Fintype Y]
    (P Q : X → ℝ) (G : X → Y → ℝ)
    (hG : ∀ x y, 0 ≤ G x y) (hr : ∀ x, ∑ y, G x y = 1) :
    RC98.bayesRisk P Q ≤ RC98.bayesRisk (fun y => ∑ x, P x*G x y) (fun y => ∑ x, Q x*G x y) := by
  unfold RC98.bayesRisk
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    (∑ x, min (P x) (Q x)) = ∑ x, ∑ y, min (P x) (Q x)*G x y := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, hr, mul_one]
    _ = ∑ y, ∑ x, min (P x) (Q x)*G x y := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro y _
      apply le_min
      · exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (hG x y))
      · exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (min_le_right _ _) (hG x y))

-- Recursive overlap sums min of the two product likelihoods over all ordered samples.
noncomputable def overlap {A : Type*} [Fintype A] (P Q : A → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, u, v => min u v
  | n+1, u, v => ∑ a, overlap P Q n (u*P a) (v*Q a)

theorem overlap_zero_left {A : Type*} [Fintype A] (P Q : A → ℝ)
    (hQ : ∀ a, 0 ≤ Q a) (n : ℕ) (v : ℝ) (hv : 0 ≤ v) : overlap P Q n 0 v = 0 := by
  induction n generalizing v with
  | zero => simp [overlap, min_eq_left hv]
  | succ n ih =>
    simp only [overlap, zero_mul]
    have he (a : A) : overlap P Q n 0 (v*Q a) = 0 := ih _ (mul_nonneg hv (hQ a))
    simp [he]

theorem overlap_zero_right {A : Type*} [Fintype A] (P Q : A → ℝ)
    (hP : ∀ a, 0 ≤ P a) (n : ℕ) (u : ℝ) (hu : 0 ≤ u) : overlap P Q n u 0 = 0 := by
  induction n generalizing u with
  | zero => simp [overlap, min_eq_right hu]
  | succ n ih =>
    simp only [overlap, mul_zero]
    have he (a : A) : overlap P Q n (u*P a) 0 = 0 := ih _ (mul_nonneg hu (hP a))
    simp [he]

-- Every outcome either has identical likelihoods or is exclusive to one hypothesis.
-- This is exactly full scene + deterministic truth-label observation.
theorem exclusive_overlap {A : Type*} [Fintype A] (P Q : A → ℝ)
    (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 ≤ Q a)
    (h : ∀ a, P a = Q a ∨ P a = 0 ∨ Q a = 0)
    (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    overlap P Q n u u = u*(∑ a, min (P a) (Q a))^n := by
  induction n generalizing u with
  | zero => simp [overlap]
  | succ n ih =>
    simp only [overlap, pow_succ]
    calc
      (∑ a, overlap P Q n (u*P a) (u*Q a)) = ∑ a, (u*min (P a) (Q a))*(∑ a, min (P a) (Q a))^n := by
        apply Finset.sum_congr rfl
        intro a _
        rcases h a with he | hp | hq
        · rw [← he, min_self, ih _ (mul_nonneg hu (hP a))]
        · simp only [hp, mul_zero, zero_mul, min_eq_left (hQ a), overlap_zero_left P Q hQ n _ (mul_nonneg hu (hQ a))]
        · simp only [hq, mul_zero, zero_mul, min_eq_right (hP a), overlap_zero_right P Q hP n _ (mul_nonneg hu (hP a))]
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

-- The actual full scene/truth likelihood has the exclusive-or-common structure.
noncomputable def fullLabel {X : Type*} (μ : X → ℝ) (b : X → Bool) (z : X × Bool) : ℝ :=
  if b z.1 = z.2 then μ z.1 else 0

theorem fullLabel_exclusive {X : Type*} (μ : X → ℝ) (b d : X → Bool) (z : X × Bool) :
    fullLabel μ b z = fullLabel μ d z ∨ fullLabel μ b z = 0 ∨ fullLabel μ d z = 0 := by
  unfold fullLabel
  split_ifs <;> simp

theorem fullLabel_overlap {X : Type*} [Fintype X]
    (μ : X → ℝ) (b d : X → Bool) (hμ : ∀ x, 0 ≤ μ x) :
    (∑ z : X × Bool, min (fullLabel μ b z) (fullLabel μ d z)) = ∑ x, if b x = d x then μ x else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  cases hb : b x <;> cases hd : d x <;> simp [fullLabel, hb, hd, min_eq_left (hμ x), min_eq_right (hμ x)]

theorem fullLabel_product_risk {X : Type*} [Fintype X]
    (μ : X → ℝ) (b d : X → Bool) (hμ : ∀ x, 0 ≤ μ x) (n : ℕ) :
    overlap (fullLabel μ b) (fullLabel μ d) n 1 1 / 2 = (∑ x, if b x = d x then μ x else 0)^n / 2 := by
  have hn (f : X → Bool) (z : X × Bool) : 0 ≤ fullLabel μ f z := by
    unfold fullLabel
    split_ifs <;> simp [hμ]
  rw [exclusive_overlap _ _ (hn b) (hn d) (fullLabel_exclusive μ b d) n 1 (by norm_num), fullLabel_overlap μ b d hμ, one_mul]

-- An unknown binary paradigm class: the only informative outcome is observed parity.
-- c is the overlap probability, r is the correlation magnitude.
noncomputable def classLikelihood (c r : ℝ) (h : Fin 2) (z : Fin 3) : ℝ :=
  if h = 0 then ![1-c,c*(1+r)/2,c*(1-r)/2] z else ![1-c,c*(1-r)/2,c*(1+r)/2] z
noncomputable def classPosterior (r : ℝ) (z : Fin 3) (h : Fin 2) : ℝ :=
  if h = 0 then ![1/2,(1+r)/2,(1-r)/2] z else ![1/2,(1-r)/2,(1+r)/2] z
noncomputable def classEvidence (c : ℝ) (z : Fin 3) : ℝ := ![1-c,c/2,c/2] z

theorem class_joint (c r : ℝ) (h : Fin 2) (z : Fin 3) :
    (1/2 : ℝ)*classLikelihood c r h z = classEvidence c z*classPosterior r z h := by
  fin_cases h <;> fin_cases z <;> simp [classLikelihood, classEvidence, classPosterior] <;> ring

theorem class_likelihood_rows (c r : ℝ) (h : Fin 2) : ∑ z, classLikelihood c r h z = 1 := by
  fin_cases h <;> simp [classLikelihood, Fin.sum_univ_succ] <;> ring

theorem class_posterior_rows (r : ℝ) (z : Fin 3) : ∑ h, classPosterior r z h = 1 := by
  fin_cases z <;> simp [classPosterior, Fin.sum_univ_succ] <;> ring

theorem class_return (c r : ℝ) (h : Fin 2) :
    RC98.composedKernel (classLikelihood c r) (classPosterior r) h h = (1+c*r^2)/2 := by
  fin_cases h <;> simp [RC98.composedKernel, classLikelihood, classPosterior, Fin.sum_univ_succ] <;> ring

theorem class_overlap_gain (c d r : ℝ) (hcd : c < d) (hr : r ≠ 0) :
    (1+c*r^2)/2 < (1+d*r^2)/2 := by
  have h := mul_pos (sub_pos.mpr hcd) (sq_pos_of_ne_zero hr)
  nlinarith only [h]

-- Uniform decision-risk continuity under perturbation of a probability law.
theorem bounded_expectation_TV {X : Type*} [Fintype X]
    (P Q f : X → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hm : ∑ x, P x = ∑ x, Q x) :
    |∑ x, (P x-Q x)*f x| ≤ B*(∑ x, |P x-Q x|)/2 := by
  have hz : (∑ x, (P x-Q x)*(B/2)) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hm, sub_self, zero_mul]
  have he : (∑ x, (P x-Q x)*f x) = ∑ x, (P x-Q x)*(f x-B/2) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero]
  rw [he]
  calc
    _ ≤ ∑ x, |(P x-Q x)*(f x-B/2)| := RC102.abs_finite_sum_le Finset.univ _
    _ ≤ ∑ x, |P x-Q x| * (B/2) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [(hf x).1], by linarith [(hf x).2]⟩
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem strict_gap_stability (good bad good' bad' ε : ℝ)
    (hg : |good'-good| ≤ ε) (hb : |bad'-bad| ≤ ε)
    (hgap : 2*ε < bad-good) : good' < bad' := by
  have h1 := (abs_le.mp hg).2
  have h2 := (abs_le.mp hb).1
  linarith

end RC104
