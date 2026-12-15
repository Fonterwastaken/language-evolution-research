import Mathlib
import Formal.Transmission

set_option autoImplicit false
open scoped BigOperators
namespace RC102

noncomputable def marginal {H Y : Type*} [Fintype H]
    (π : H → ℝ) (Q : H → Y → ℝ) (y : Y) : ℝ := ∑ h, π h * Q h y

noncomputable def posterior {H Y : Type*} [Fintype H]
    (π : H → ℝ) (Q : H → Y → ℝ) (y : Y) (h : H) : ℝ :=
  π h * Q h y / marginal π Q y

noncomputable def kernel {H Y : Type*} [Fintype H] [Fintype Y]
    (π : H → ℝ) (Q : H → Y → ℝ) (h k : H) : ℝ :=
  ∑ y, Q h y * posterior π Q y k

noncomputable def mean {H : Type*} [Fintype H] (p f : H → ℝ) : ℝ := ∑ h, p h * f h

-- Zero marginal outputs are discarded before applying this theorem.
theorem bayes_factorization {H Y : Type*} [Fintype H]
    (π : H → ℝ) (Q : H → Y → ℝ) (hw : ∀ y, 0 < marginal π Q y) (h : H) (y : Y) :
    π h * Q h y = marginal π Q y * posterior π Q y h := by
  unfold posterior
  field_simp [ne_of_gt (hw y)] <;> ring

theorem posterior_normalized {H Y : Type*} [Fintype H]
    (π : H → ℝ) (Q : H → Y → ℝ) (hw : ∀ y, 0 < marginal π Q y) (y : Y) :
    ∑ h, posterior π Q y h = 1 := by
  unfold posterior
  rw [← Finset.sum_div]
  change marginal π Q y / marginal π Q y = 1
  exact div_self (ne_of_gt (hw y))

theorem posterior_nonnegative {H Y : Type*} [Fintype H]
    (π : H → ℝ) (Q : H → Y → ℝ) (hp : ∀ h, 0 ≤ π h)
    (hQ : ∀ h y, 0 ≤ Q h y) (hw : ∀ y, 0 < marginal π Q y) (y : Y) (h : H) :
    0 ≤ posterior π Q y h :=
  div_nonneg (mul_nonneg (hp h) (hQ h y)) (le_of_lt (hw y))

theorem kernel_rows {H Y : Type*} [Fintype H] [Fintype Y]
    (π : H → ℝ) (Q : H → Y → ℝ) (hw : ∀ y, 0 < marginal π Q y)
    (hQ : ∀ h, ∑ y, Q h y = 1) (h : H) : ∑ k, kernel π Q h k = 1 := by
  classical
  unfold kernel
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, posterior_normalized π Q hw, mul_one, hQ]

theorem kernel_nonnegative {H Y : Type*} [Fintype H] [Fintype Y]
    (π : H → ℝ) (Q : H → Y → ℝ) (hp : ∀ h, 0 ≤ π h)
    (hQ : ∀ h y, 0 ≤ Q h y) (hw : ∀ y, 0 < marginal π Q y) (h k : H) :
    0 ≤ kernel π Q h k := by
  unfold kernel
  apply Finset.sum_nonneg
  intro y _
  exact mul_nonneg (hQ h y) (posterior_nonnegative π Q hp hQ hw y k)

theorem kernel_joint {H Y : Type*} [Fintype H] [Fintype Y]
    (π : H → ℝ) (Q : H → Y → ℝ) (hw : ∀ y, 0 < marginal π Q y) (h k : H) :
    π h * kernel π Q h k = ∑ y, marginal π Q y * posterior π Q y h * posterior π Q y k := by
  unfold kernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_assoc, bayes_factorization π Q hw h y]

theorem detailed_balance {H Y : Type*} [Fintype H] [Fintype Y]
    (π : H → ℝ) (Q : H → Y → ℝ) (hw : ∀ y, 0 < marginal π Q y) (h k : H) :
    π h * kernel π Q h k = π k * kernel π Q k h := by
  rw [kernel_joint π Q hw h k, kernel_joint π Q hw k h]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem kernel_stationary {H Y : Type*} [Fintype H] [Fintype Y]
    (π : H → ℝ) (Q : H → Y → ℝ) (hw : ∀ y, 0 < marginal π Q y)
    (hQ : ∀ h, ∑ y, Q h y = 1) : RC98.Stationary (kernel π Q) π := by
  intro k
  symm
  calc
    (∑ h, π h * kernel π Q h k) = ∑ h, π k * kernel π Q k h := by
      apply Finset.sum_congr rfl
      intro h _
      exact detailed_balance π Q hw h k
    _ = π k := by rw [← Finset.mul_sum, kernel_rows π Q hw hQ k, mul_one]

theorem kernel_bilinear {H Y : Type*} [Fintype H] [Fintype Y]
    (π : H → ℝ) (Q : H → Y → ℝ) (hw : ∀ y, 0 < marginal π Q y)
    (f g : H → ℝ) :
    (∑ h, ∑ k, (π h * kernel π Q h k) * (f h * g k)) =
      ∑ y, marginal π Q y * mean (posterior π Q y) f * mean (posterior π Q y) g := by
  classical
  simp only [kernel_joint π Q hw, Finset.sum_mul]
  calc
    (∑ h, ∑ k, ∑ y, marginal π Q y * posterior π Q y h * posterior π Q y k * (f h * g k)) =
        ∑ y, ∑ h, ∑ k, marginal π Q y * posterior π Q y h * posterior π Q y k * (f h * g k) := by
          calc
            _ = ∑ h, ∑ y, ∑ k, marginal π Q y * posterior π Q y h * posterior π Q y k * (f h * g k) := by
              apply Finset.sum_congr rfl
              intro h _
              exact Finset.sum_comm
            _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      unfold mean
      calc
        (∑ h, ∑ k, marginal π Q y * posterior π Q y h * posterior π Q y k * (f h * g k)) =
            ∑ h, (marginal π Q y * (posterior π Q y h * f h)) * (∑ k, posterior π Q y k * g k) := by
              apply Finset.sum_congr rfl
              intro h _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              ring
        _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem kernel_positive_semidefinite {H Y : Type*} [Fintype H] [Fintype Y]
    (π : H → ℝ) (Q : H → Y → ℝ) (hw : ∀ y, 0 < marginal π Q y) (f : H → ℝ) :
    0 ≤ ∑ h, ∑ k, (π h * kernel π Q h k) * (f h * f k) := by
  rw [kernel_bilinear π Q hw f f]
  apply Finset.sum_nonneg
  intro y _
  rw [mul_assoc, ← pow_two]
  exact mul_nonneg (le_of_lt (hw y)) (sq_nonneg _)

-- A stochastic garbling of the original observation; the garbling does not depend on h.
noncomputable def garble {H Y Z : Type*} [Fintype Y]
    (Q : H → Y → ℝ) (G : Y → Z → ℝ) (h : H) (z : Z) : ℝ := ∑ y, Q h y * G y z

theorem marginal_garble {H Y Z : Type*} [Fintype H] [Fintype Y]
    (π : H → ℝ) (Q : H → Y → ℝ) (G : Y → Z → ℝ) (z : Z) :
    marginal π (garble Q G) z = ∑ y, marginal π Q y * G y z := by
  classical
  unfold marginal garble
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem posterior_garble_joint {H Y Z : Type*} [Fintype H] [Fintype Y]
    (π : H → ℝ) (Q : H → Y → ℝ) (G : Y → Z → ℝ)
    (hw : ∀ y, 0 < marginal π Q y) (hv : ∀ z, 0 < marginal π (garble Q G) z)
    (h : H) (z : Z) :
    marginal π (garble Q G) z * posterior π (garble Q G) z h =
      ∑ y, (marginal π Q y * G y z) * posterior π Q y h := by
  rw [← bayes_factorization π (garble Q G) hv h z]
  unfold garble
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_assoc, bayes_factorization π Q hw h y]
  ring

theorem mean_garble_joint {H Y Z : Type*} [Fintype H] [Fintype Y]
    (π : H → ℝ) (Q : H → Y → ℝ) (G : Y → Z → ℝ)
    (hw : ∀ y, 0 < marginal π Q y) (hv : ∀ z, 0 < marginal π (garble Q G) z)
    (f : H → ℝ) (z : Z) :
    marginal π (garble Q G) z * mean (posterior π (garble Q G) z) f =
      ∑ y, (marginal π Q y * G y z) * mean (posterior π Q y) f := by
  classical
  unfold mean
  rw [Finset.mul_sum]
  simp only [← mul_assoc, posterior_garble_joint π Q G hw hv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ring

-- Unnormalized finite conditional variance, avoiding divisions by coarse mass.
theorem weighted_variance_mass {Y : Type*} [Fintype Y] (a b : Y → ℝ) (v c : ℝ)
    (ha : ∑ y, a y = v) (hb : ∑ y, a y * b y = v*c) :
    (∑ y, a y * (b y-c)^2) = (∑ y, a y * (b y)^2) - v*c^2 := by
  calc
    (∑ y, a y * (b y-c)^2) = ∑ y, (a y * (b y)^2 - (2*c)*(a y*b y) + c^2*a y) := by
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb, ha]
      ring

theorem garbling_variance {H Y Z : Type*} [Fintype H] [Fintype Y] [Fintype Z]
    (π : H → ℝ) (Q : H → Y → ℝ) (G : Y → Z → ℝ)
    (hw : ∀ y, 0 < marginal π Q y) (hv : ∀ z, 0 < marginal π (garble Q G) z)
    (hG : ∀ y, ∑ z, G y z = 1) (f : H → ℝ) :
    (∑ y, marginal π Q y * (mean (posterior π Q y) f)^2) -
      (∑ z, marginal π (garble Q G) z * (mean (posterior π (garble Q G) z) f)^2) =
      ∑ z, ∑ y, (marginal π Q y * G y z) *
        (mean (posterior π Q y) f - mean (posterior π (garble Q G) z) f)^2 := by
  classical
  have hvar (z : Z) := weighted_variance_mass
    (fun y => marginal π Q y * G y z) (fun y => mean (posterior π Q y) f)
    (marginal π (garble Q G) z) (mean (posterior π (garble Q G) z) f)
    (marginal_garble π Q G z).symm (mean_garble_joint π Q G hw hv f z).symm
  simp only [hvar, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  calc
    marginal π Q y * (mean (posterior π Q y) f)^2 =
        (marginal π Q y * (mean (posterior π Q y) f)^2) * (∑ z, G y z) := by rw [hG y, mul_one]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring

theorem garbling_order {H Y Z : Type*} [Fintype H] [Fintype Y] [Fintype Z]
    (π : H → ℝ) (Q : H → Y → ℝ) (G : Y → Z → ℝ)
    (hw : ∀ y, 0 < marginal π Q y) (hv : ∀ z, 0 < marginal π (garble Q G) z)
    (hG : ∀ y, ∑ z, G y z = 1) (hn : ∀ y z, 0 ≤ G y z) (f : H → ℝ) :
    (∑ h, ∑ k, (π h * kernel π (garble Q G) h k) * (f h * f k)) ≤
      ∑ h, ∑ k, (π h * kernel π Q h k) * (f h * f k) := by
  rw [kernel_bilinear π (garble Q G) hv f f, kernel_bilinear π Q hw f f]
  apply sub_nonneg.mp
  simp only [mul_assoc, ← pow_two]
  rw [garbling_variance π Q G hw hv hG f]
  apply Finset.sum_nonneg
  intro z _
  apply Finset.sum_nonneg
  intro y _
  exact mul_nonneg (mul_nonneg (le_of_lt (hw y)) (hn y z)) (sq_nonneg _)

-- Exact prior-weighted one-step return is the posterior collision functional.
theorem kernel_return {H Y : Type*} [Fintype H] [Fintype Y]
    (π : H → ℝ) (Q : H → Y → ℝ) (hw : ∀ y, 0 < marginal π Q y) :
    (∑ h, π h * kernel π Q h h) = ∑ y, marginal π Q y * ∑ h, (posterior π Q y h)^2 := by
  classical
  simp only [kernel_joint π Q hw]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  ring

-- Label observations turn a scene channel into a meaning-hypothesis channel.
noncomputable def labelled {X I Y B : Type*} [Fintype X] [DecidableEq B]
    (μ : X → ℝ) (Q : X → Y → ℝ) (label : I → X → B) (i : I) (yb : Y × B) : ℝ :=
  ∑ x, if label i x = yb.2 then μ x * Q x yb.1 else 0

-- Garbling the transcript while retaining the truth label commutes with the lift.
theorem labelled_garble {X I Y Z B : Type*} [Fintype X] [Fintype Y] [DecidableEq B]
    (μ : X → ℝ) (Q : X → Y → ℝ) (G : Y → Z → ℝ) (label : I → X → B) (i : I) (z : Z) (b : B) :
    labelled μ (garble Q G) label i (z,b) = ∑ y, labelled μ Q label i (y,b) * G y z := by
  classical
  unfold labelled garble
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : label i x = b
  · simp only [hx, if_true, Finset.mul_sum, mul_assoc]
  · simp [hx]

-- A finite minorization bound yields a strict contraction on signed zero-mass laws.
theorem abs_finite_sum_le {H : Type*} (s : Finset H) (f : H → ℝ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact le_trans (abs_add_le _ _) (add_le_add_left ih _)

theorem minorization_contraction {H : Type*} [Fintype H]
    (K : H → H → ℝ) (r d : H → ℝ) (ε : ℝ)
    (hr : ∑ j, r j = 1) (hK : ∀ i, ∑ j, K i j = 1)
    (hminor : ∀ i j, ε*r j ≤ K i j) (hd : ∑ i, d i = 0) :
    (∑ j, |∑ i, d i*K i j|) ≤ (1-ε)*(∑ i, |d i|) := by
  classical
  let A : H → H → ℝ := fun i j => K i j - ε*r j
  have hA : ∀ i j, 0 ≤ A i j := fun i j => sub_nonneg.mpr (hminor i j)
  have hrow : ∀ i, ∑ j, A i j = 1-ε := by
    intro i
    simp only [A, Finset.sum_sub_distrib, ← Finset.mul_sum, hr, hK, mul_one]
  have hdiff : ∀ j, (∑ i, d i*K i j) = ∑ i, d i*A i j := by
    intro j
    have he : (∑ i, d i*(ε*r j)) = 0 := by rw [← Finset.sum_mul, hd, zero_mul]
    simp only [A, mul_sub, Finset.sum_sub_distrib, he, sub_zero]
  simp only [hdiff]
  calc
    (∑ j, |∑ i, d i*A i j|) ≤ ∑ j, ∑ i, |d i*A i j| := by
      apply Finset.sum_le_sum
      intro j _
      exact abs_finite_sum_le Finset.univ (fun i => d i*A i j)
    _ = ∑ i, ∑ j, |d i*A i j| := Finset.sum_comm
    _ = (1-ε)*(∑ i, |d i|) := by
      simp only [abs_mul, abs_of_nonneg (hA _ _)]
      simp only [← Finset.mul_sum, hrow]
      rw [← Finset.sum_mul, mul_comm]

theorem minorization_unique {H : Type*} [Fintype H]
    (K : H → H → ℝ) (r p q : H → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hr : ∑ j, r j = 1) (hK : ∀ i, ∑ j, K i j = 1)
    (hminor : ∀ i j, ε*r j ≤ K i j)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hsp : RC98.Stationary K p) (hsq : RC98.Stationary K q) : p = q := by
  classical
  have hd : (∑ i, (p i-q i)) = 0 := by rw [Finset.sum_sub_distrib, hp, hq, sub_self]
  have he (j : H) : (∑ i, (p i-q i)*K i j) = p j-q j := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← hsp j, ← hsq j]
  have h := minorization_contraction K r (fun i => p i-q i) ε hr hK hminor hd
  simp only [he] at h
  have hsum : 0 ≤ ∑ i, |p i-q i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hz : (∑ i, |p i-q i|) = 0 := by
    by_contra hn
    have hpos : 0 < ∑ i, |p i-q i| := lt_of_le_of_ne hsum (Ne.symm hn)
    have hp := mul_pos hε hpos
    nlinarith only [h, hp]
  funext i
  have hi : |p i-q i| ≤ ∑ j, |p j-q j| := by
    apply Finset.single_le_sum (f := fun j => |p j-q j|)
    · intro j _
      exact abs_nonneg _
    · exact Finset.mem_univ i
  rw [hz] at hi
  have ha : |p i-q i| = 0 := le_antisymm hi (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp ha)

-- Full-support teacher channels give minorization by any fixed learner row.
theorem composed_minorization {H Y : Type*} [Fintype Y]
    (L : H → Y → ℝ) (T : Y → H → ℝ) (y : Y) (ε : ℝ)
    (hL : ∀ i z, 0 ≤ L i z) (hT : ∀ z j, 0 ≤ T z j)
    (hε : ∀ i, ε ≤ L i y) (i j : H) :
    ε*T y j ≤ RC98.composedKernel L T i j := by
  classical
  apply le_trans (mul_le_mul_of_nonneg_right (hε i) (hT y j))
  unfold RC98.composedKernel
  apply Finset.single_le_sum (f := fun z => L i z*T z j)
  · intro z _
    exact mul_nonneg (hL i z) (hT z j)
  · exact Finset.mem_univ y

-- The labelled likelihood is an actual stochastic channel, not an arbitrary score.
theorem labelled_nonnegative {X I Y B : Type*} [Fintype X] [DecidableEq B]
    (μ : X → ℝ) (Q : X → Y → ℝ) (label : I → X → B)
    (hμ : ∀ x, 0 ≤ μ x) (hQ : ∀ x y, 0 ≤ Q x y) (i : I) (yb : Y × B) :
    0 ≤ labelled μ Q label i yb := by
  unfold labelled
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact mul_nonneg (hμ x) (hQ x yb.1)
  · exact le_rfl

theorem labelled_normalized {X I Y B : Type*} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
    (μ : X → ℝ) (Q : X → Y → ℝ) (label : I → X → B)
    (hμ : ∑ x, μ x = 1) (hQ : ∀ x, ∑ y, Q x y = 1) (i : I) :
    ∑ y, ∑ b, labelled μ Q label i (y,b) = 1 := by
  classical
  calc
    (∑ y, ∑ b, labelled μ Q label i (y,b)) = ∑ y, ∑ x, μ x * Q x y := by
      apply Finset.sum_congr rfl
      intro y _
      unfold labelled
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp
    _ = ∑ x, ∑ y, μ x * Q x y := Finset.sum_comm
    _ = 1 := by simp only [← Finset.mul_sum, hQ, mul_one, hμ]

end RC102
