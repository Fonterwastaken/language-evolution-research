import Formal.RC112Synthesis

set_option autoImplicit false
open scoped BigOperators
namespace RC131

-- General-n cut-size bounds, including the integer parity correction.
theorem cut_lower (n k : ℕ) (hk : 1 ≤ k) (hkn : k+1 ≤ n) :
    (n:ℝ)-1 ≤ (k:ℝ)*((n:ℝ)-(k:ℝ)) := by
  have ha : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hb : (k:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hkn
  have h := mul_nonneg (show 0≤(k:ℝ)-1 by linarith)
    (show 0≤(n:ℝ)-(k:ℝ)-1 by linarith)
  nlinarith only [h]

theorem cut_upper_even (m k : ℕ) :
    (k:ℝ)*(2*(m:ℝ)-(k:ℝ)) ≤ (m:ℝ)^2 := by
  nlinarith only [sq_nonneg ((k:ℝ)-(m:ℝ))]

theorem cut_upper_odd (m k : ℕ) :
    (k:ℝ)*(2*(m:ℝ)+1-(k:ℝ)) ≤ (m:ℝ)*((m:ℝ)+1) := by
  by_cases h : k ≤ m
  · have hh : (k:ℝ)≤(m:ℝ) := by exact_mod_cast h
    have H := mul_nonneg (show 0≤(m:ℝ)-(k:ℝ) by linarith)
      (show 0≤(m:ℝ)+1-(k:ℝ) by linarith)
    nlinarith only [H]
  · have hh : m+1≤k := by omega
    have HH : (m:ℝ)+1≤(k:ℝ) := by exact_mod_cast hh
    have H := mul_nonneg (show 0≤(k:ℝ)-(m:ℝ) by linarith)
      (show 0≤(k:ℝ)-(m:ℝ)-1 by linarith)
    nlinarith only [H]

-- The sharp inequalities are for arbitrary real cue weights, not a grid.
theorem weighted_cut_interval {Z : Type*} [Fintype Z] (w : Z → ℝ)
    (k : Z → ℕ) (n : ℕ) (M : ℝ)
    (hw : ∀ z,0 ≤ w z) (hs : ∑ z,w z=1)
    (hn : 2≤n) (hk : ∀ z,k z≤n)
    (hM : 0≤M)
    (hmax : ∀ z,(k z:ℝ)*((n:ℝ)-(k z:ℝ))≤M) :
    let D := ∑ z,w z*((k z:ℝ)*((n:ℝ)-(k z:ℝ)))
    let R := ∑ z,if k z=0 ∨ k z=n then 0 else w z
    ((n:ℝ)-1)*R≤D ∧ D≤M*R ∧ R≤1 := by
  classical
  dsimp
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    by_cases h : k z=0 ∨ k z=n
    · rcases h with h|h <;> simp [h]
    · have hpos : 1≤k z := by omega
      have hlt : k z+1≤n := by have H := hk z; omega
      rw [if_neg h]
      have H := mul_le_mul_of_nonneg_right (cut_lower n (k z) hpos hlt) (hw z)
      simpa only [mul_comm] using H
  · constructor
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      by_cases h : k z=0 ∨ k z=n
      · rcases h with h|h <;> simp [h]
      · rw [if_neg h]
        have H := mul_le_mul_of_nonneg_left (hmax z) (hw z)
        simpa only [mul_comm] using H
    · rw [← hs]
      apply Finset.sum_le_sum
      intro z _
      split_ifs
      · exact hw z
      · exact le_rfl

-- Any randomized response rule, even with arbitrary latent hypotheses,
-- has chance mean accuracy under identical complete observation laws.
theorem identical_experiment_chance {Z : Type*} [Fintype Z] (p response : Z → ℝ)
    (hp : ∑ z,p z=1) :
    ((∑ z,p z*response z)+(∑ z,p z*(1-response z)))/2=1/2 := by
  have h : (∑ z,p z*response z)+(∑ z,p z*(1-response z))=1 := by
    calc
      _ = ∑ z,(p z*response z+p z*(1-response z)) := by rw [Finset.sum_add_distrib]
      _ = ∑ z,p z := by
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = 1 := hp
  rw [h]

end RC131
