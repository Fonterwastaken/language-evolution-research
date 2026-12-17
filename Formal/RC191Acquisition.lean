import Formal.RC115Quantifier

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
open scoped BigOperators
namespace RC191

def rule (m : Fin 16) (x : Fin 4) : Bool :=
  decide (m.val / 2^x.val % 2 = 1)

def rep (m : Fin 16) : Fin 16 :=
  if m = 4 then 1 else if m = 6 then 3 else if m = 10 then 5
  else if m = 12 then 9 else if m = 14 then 11 else m

def gap (Q : Fin 4 → Fin 4 → ℕ) (a b : Fin 16) : ℕ :=
  ∑ z, ((max (RC115.joint Q (rule a) z true) (RC115.joint Q (rule b) z true) -
          min (RC115.joint Q (rule a) z true) (RC115.joint Q (rule b) z true)) +
         (max (RC115.joint Q (rule a) z false) (RC115.joint Q (rule b) z false) -
          min (RC115.joint Q (rule a) z false) (RC115.joint Q (rule b) z false)))

theorem masks_distinct : ∀ a b : Fin 16,
    (∀ x, rule a x = rule b x) → a = b := by decide

theorem targets : (∀ x, rule 3 x = RC115.f x) ∧
    (∀ x, rule 6 x = RC115.g x) := by decide

theorem same_classification : ∀ a b : Fin 16,
    (∀ z y, RC115.joint RC115.same (rule a) z y =
      RC115.joint RC115.same (rule b) z y) ↔ rep a = rep b := by decide

theorem class_count : (Finset.univ.image rep).card = 11 := by decide

theorem separate_identification : ∀ a b : Fin 16,
    (∀ z y, RC115.joint RC115.separate (rule a) z y =
      RC115.joint RC115.separate (rule b) z y) ↔ a = b := by decide

theorem separate_min_gap : ∀ a b : Fin 16, a ≠ b →
    32 ≤ gap RC115.separate a b := by decide

theorem gap_attained : gap RC115.separate 3 6 = 32 := by decide

theorem same_rows : ∀ w, RC115.same 0 w = RC115.same 2 w := by decide

theorem separate_rows : RC115.separate 0 1 ≠ RC115.separate 2 1 := by decide

theorem separate_positive : ∀ x w, 0 < RC115.separate x w := by decide

theorem no_same_to_separate (G : Fin 4 → Fin 4 → ℝ) :
    ¬ (∀ x z, (∑ w, (RC115.same x w : ℝ) * G w z) =
      (RC115.separate x z : ℝ)) := by
  intro H
  have he : (∑ w, (RC115.same 0 w : ℝ) * G w 1) =
      ∑ w, (RC115.same 2 w : ℝ) * G w 1 := by
    apply Finset.sum_congr rfl
    intro w hw
    rw [same_rows w]
  rw [H 0 1, H 2 1] at he
  exact separate_rows (by exact_mod_cast he)

theorem no_separate_to_same (G : Fin 4 → Fin 4 → ℝ)
    (hn : ∀ w z, 0 ≤ G w z) :
    ¬ (∀ x z, (∑ w, (RC115.separate x w : ℝ) * G w z) =
      (RC115.same x z : ℝ)) := by
  intro H
  have hzero : ∀ w, G w 0 = 0 := by
    intro w
    have hp : (0 : ℝ) < (RC115.separate 1 w : ℝ) := by
      exact_mod_cast separate_positive 1 w
    have hs : (RC115.separate 1 w : ℝ) * G w 0 ≤ 0 := by
      calc
        _ ≤ ∑ v : Fin 4, (RC115.separate 1 v : ℝ) * G v 0 :=
          Finset.single_le_sum (fun v _ => mul_nonneg (Nat.cast_nonneg _) (hn v 0))
            (Finset.mem_univ w)
        _ = 0 := by
          rw [H 1 0, show RC115.same 1 0 = 0 from by decide]
          norm_num
    by_contra hne
    have hg : 0 < G w 0 := lt_of_le_of_ne (hn w 0) (Ne.symm hne)
    exact (not_lt_of_ge hs) (mul_pos hp hg)
  have he := H 3 0
  simp only [hzero, mul_zero, Finset.sum_const_zero] at he
  rw [show RC115.same 3 0 = 8 from by decide] at he
  norm_num at he

def likelihood (Q : Fin 4 → Fin 4 → ℕ) (h : Fin 4 → Bool)
    (xs : List (Fin 4 × Bool)) : ℕ :=
  (xs.map (fun d => RC115.joint Q h d.1 d.2)).prod

theorem same_all_sequences (xs : List (Fin 4 × Bool)) :
    likelihood RC115.same RC115.f xs = likelihood RC115.same RC115.g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [likelihood, List.map_cons, List.prod_cons] at *
    rw [RC115.exact_matching.1 a.1 a.2, ih]

-- The equal-target averaged accuracy under an identical data law.
theorem equal_law_half {D : Type*} (S : Finset D) (p a : D → ℝ)
    (hm : ∑ d ∈ S, p d = 1) :
    ((∑ d ∈ S, p d * a d) + (∑ d ∈ S, p d * (1-a d)))/2 = 1/2 := by
  have he : (∑ d ∈ S, p d * a d) + (∑ d ∈ S, p d * (1-a d)) =
      ∑ d ∈ S, p d := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  rw [he, hm]

end RC191
