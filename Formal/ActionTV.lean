import Formal.GeneralDecision
import Formal.Review

set_option autoImplicit false
open scoped BigOperators
namespace RC108TV

-- The actual labelled likelihood has a signed positive-label contrast and its negative.
theorem labelledTV_contrast {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (Q : X → Y → ℝ) (b d : X → ℝ) :
    RC103.labelledTV p Q b d = ∑ y, |RC108.contrast p (fun x => b x-d x) (fun x => Q x y)| := by
  have ht (y : Y) : RC103.trueMass p Q b y-RC103.trueMass p Q d y = RC108.contrast p (fun x => b x-d x) (fun x => Q x y) := by
    unfold RC103.trueMass RC108.contrast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hf (y : Y) : RC103.falseMass p Q b y-RC103.falseMass p Q d y = -(RC103.trueMass p Q b y-RC103.trueMass p Q d y) := by
    rw [RC103.complement_mass, RC103.complement_mass]
    ring
  unfold RC103.labelledTV
  simp only [hf,abs_neg,ht,← two_mul,← Finset.mul_sum]
  ring

-- Data processing for arbitrary common observation channels, not only deterministic trees.
theorem labelledTV_garble {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p : X → ℝ) (Q : X → Y → ℝ) (G : Y → Z → ℝ) (b d : X → ℝ)
    (hG : ∀ y z, 0 ≤ G y z) (hr : ∀ y, ∑ z, G y z=1) :
    RC103.labelledTV p (RC102.garble Q G) b d ≤ RC103.labelledTV p Q b d := by
  rw [labelledTV_contrast,labelledTV_contrast]
  let h := fun x => b x-d x
  let r := fun y => RC108.contrast p h (fun x => Q x y)
  have he (z : Z) : RC108.contrast p h (fun x => RC102.garble Q G x z) = ∑ y, r y*G y z := by
    unfold RC108.contrast RC102.garble
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    unfold r RC108.contrast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  change (∑ z, |RC108.contrast p h (fun x => RC102.garble Q G x z)|) ≤ ∑ y, |r y|
  simp only [he]
  calc
    (∑ z, |∑ y, r y*G y z|) ≤ ∑ z, ∑ y, |r y*G y z| := Finset.sum_le_sum (fun z _ => RC102.abs_finite_sum_le Finset.univ (fun y => r y*G y z))
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [abs_mul,abs_of_nonneg (hG _ _),← Finset.mul_sum,hr,mul_one]

noncomputable def actionChannel {X : Type*} (q : X → ℝ) (x : X) (a : Bool) : ℝ := if a then q x else 1-q x

theorem action_channel_identity {X : Type*} [Fintype X] (p b d q : X → ℝ) :
    RC103.labelledTV p (actionChannel q) b d = RC108.tvAction (∑ x, p x*(b x-d x)) (RC108.contrast p (fun x => b x-d x) q) := by
  rw [labelledTV_contrast]
  have h : RC108.contrast p (fun x => b x-d x) (fun x => actionChannel q x false) = (∑ x, p x*(b x-d x))-RC108.contrast p (fun x => b x-d x) q := by
    simp only [RC108.contrast,actionChannel,Bool.false_eq_true,if_false,mul_sub,mul_one,Finset.sum_sub_distrib]
  have h1 : RC108.contrast p (fun x => b x-d x) (fun x => actionChannel q x true) = RC108.contrast p (fun x => b x-d x) q := by simp [actionChannel]
  simp only [Fintype.sum_bool,h,h1,RC108.tvAction]
  ring

-- An actual observation channel that supports a common action decoder is subject to
-- the quantitative regret bound (conditional on one fixed public price).
theorem actual_channel_regret {X Y : Type*} [Fintype X] [Fintype Y]
    (p b d q a c : X → ℝ) (Q : X → Y → ℝ) (G : Y → Bool → ℝ) (δ : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hh : ∀ x, |b x-d x| ≤ 1) (hδ : 0 < δ) (hc : ∀ x, δ ≤ c x)
    (hG : ∀ y z, 0 ≤ G y z) (hr : ∀ y, ∑ z, G y z=1)
    (hdecode : RC102.garble Q G = actionChannel q) :
    RC108.tvAction (∑ x, p x*(b x-d x)) (RC108.contrast p (fun x => b x-d x) a) -
      2*(∑ x, p x*c x*|q x-a x|)/δ ≤ RC103.labelledTV p Q b d := by
  have h1 := labelledTV_garble p Q G b d hG hr
  rw [hdecode,action_channel_identity] at h1
  have h2 := RC108.price_regret_bound p (fun x => b x-d x) q a c (∑ x, p x*(b x-d x)) δ hp hh hδ hc
  linarith

-- Common independent label noise scales the entire TV exactly (soft labels included).
theorem common_noise_tv {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (Q : X → Y → ℝ) (b d : X → ℝ) (e : ℝ) (he : e ≤ 1/2) :
    RC103.labelledTV p Q (fun x => e+(1-2*e)*b x) (fun x => e+(1-2*e)*d x) = (1-2*e)*RC103.labelledTV p Q b d := by
  rw [labelledTV_contrast,labelledTV_contrast,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have h : RC108.contrast p (fun x => (e+(1-2*e)*b x)-(e+(1-2*e)*d x)) (fun x => Q x y) = (1-2*e)*RC108.contrast p (fun x => b x-d x) (fun x => Q x y) := by
    unfold RC108.contrast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-2*e)]

-- A sequence of successive suffix contrasts cannot hide its signed increments.
-- This is the discrete total variation inequality used for arbitrary scene counts.
theorem suffix_variation (n : ℕ) (s : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, |s i-s (i+1)|) ≤ |s 0|+|s n|+2*(∑ i ∈ Finset.range n, |s i|)-2*|s 0| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have h := abs_sub_le (s n) (0:ℝ) (s (n+1))
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith

end RC108TV
