import Formal.Robustness

set_option autoImplicit false
open scoped BigOperators
namespace RC107Horizon
open RC104

-- Overlap is positively homogeneous and superadditive in the prior weights.
theorem overlap_scale {X : Type*} [Fintype X] (P Q : X → ℝ) (n : ℕ) (u v t : ℝ) (ht : 0 ≤ t) :
    overlap P Q n (t*u) (t*v) = t*overlap P Q n u v := by
  induction n generalizing u v with
  | zero =>
    rcases le_total u v with h|h
    · simp [overlap,min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h ht)]
    · simp [overlap,min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h ht)]
  | succ n ih =>
    simp only [overlap, mul_assoc, ih, Finset.mul_sum]

theorem overlap_add {X : Type*} [Fintype X] (P Q : X → ℝ) (n : ℕ) (u v a b : ℝ) :
    overlap P Q n u v + overlap P Q n a b ≤ overlap P Q n (u+a) (v+b) := by
  induction n generalizing u v a b with
  | zero =>
    simp only [overlap]
    exact le_min (add_le_add (min_le_left _ _) (min_le_left _ _)) (add_le_add (min_le_right _ _) (min_le_right _ _))
  | succ n ih =>
    simp only [overlap, ← Finset.sum_add_distrib, add_mul]
    exact Finset.sum_le_sum (fun x _ => ih _ _ _ _)

theorem overlap_sum {X I : Type*} [Fintype X] (P Q : X → ℝ) (n : ℕ) (s : Finset I) (u v : I → ℝ) :
    (∑ i ∈ s, overlap P Q n (u i) (v i)) ≤ overlap P Q n (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := overlap_scale P Q n 0 0 0 (by norm_num)
    simp only [zero_mul] at h
    simp [h]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact le_trans (add_le_add_left ih _) (overlap_add P Q n _ _ _ _)

-- Common stochastic garbling cannot decrease Bayes error at any horizon or prior.
theorem all_horizon_garbling {X Y : Type*} [Fintype X] [Fintype Y]
    (P Q : X → ℝ) (G : X → Y → ℝ) (hg : ∀ x y, 0 ≤ G x y) (hr : ∀ x, ∑ y, G x y = 1)
    (n : ℕ) (u v : ℝ) :
    overlap P Q n u v ≤ overlap (fun y => ∑ x, P x*G x y) (fun y => ∑ x, Q x*G x y) n u v := by
  let P' : Y → ℝ := fun y => ∑ x, P x*G x y
  let Q' : Y → ℝ := fun y => ∑ x, Q x*G x y
  change overlap P Q n u v ≤ overlap P' Q' n u v
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    simp only [overlap]
    calc
      _ ≤ ∑ x, overlap P' Q' n (u*P x) (v*Q x) := Finset.sum_le_sum (fun x _ => ih _ _)
      _ = ∑ x, ∑ y, overlap P' Q' n (u*(P x*G x y)) (v*(Q x*G x y)) := by
        apply Finset.sum_congr rfl
        intro x _
        calc
          _ = (∑ y, G x y)*overlap P' Q' n (u*P x) (v*Q x) := by rw [hr x,one_mul]
          _ = _ := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro y _
            rw [← overlap_scale P' Q' n _ _ _ (hg x y)]
            congr 1 <;> ring
      _ = ∑ y, ∑ x, overlap P' Q' n (u*(P x*G x y)) (v*(Q x*G x y)) := Finset.sum_comm
      _ ≤ ∑ y, overlap P' Q' n (u*P' y) (v*Q' y) := by
        apply Finset.sum_le_sum
        intro y _
        unfold P' Q'
        rw [Finset.mul_sum,Finset.mul_sum]
        exact overlap_sum P' Q' n Finset.univ _ _

theorem bsc_map_gap (p e : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1/2) :
    max (p*(1-e)) ((1-p)*e) + max (p*e) ((1-p)*(1-e)) - max p (1-p) = max 0 (min p (1-p)-e) := by
  simp only [max_def,min_def]
  split_ifs <;> nlinarith

-- The one-step unknown-meaning comparison lifts to every independent-trial horizon.
theorem tagged_all_horizons {C : Type*} [Fintype C] [DecidableEq C]
    (common : Bool → C → ℝ) (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) (n : ℕ) (u v : ℝ) :
    overlap (RC107.channelB common e false) (RC107.channelB common e true) n u v ≤
    overlap (RC107.channelA common e false) (RC107.channelA common e true) n u v := by
  have h := all_horizon_garbling (RC107.channelB common e false) (RC107.channelB common e true)
    (RC107.taggedGarble e) (RC107.tagged_nonnegative e he he') (RC107.tagged_rows e) n u v
  simpa only [RC107.tagged_dominance] using h

end RC107Horizon
