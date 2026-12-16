import Mathlib

set_option autoImplicit false
open scoped BigOperators
namespace RC136Majority

-- Fair tie: the expectation of the majority sign is zero at a tie.
noncomputable def majority (s : ℤ) : ℝ :=
  if 0 < s then 1 else if s < 0 then -1 else 0

noncomputable def pivot (s : ℤ) : ℝ :=
  (majority (s+1)-majority (s-1))/2

theorem pivot_formula (s : ℤ) :
    pivot s=if s=0 then 1 else if s=1 ∨ s= -1 then 1/2 else 0 := by
  by_cases h0 : s=0
  · subst s; norm_num [pivot,majority]
  by_cases hp : s=1
  · subst s; norm_num [pivot,majority]
  by_cases hn : s= -1
  · subst s; norm_num [pivot,majority]
  by_cases hs : 0<s
  · have h1 : 0<s+1 := by omega
    have h2 : 0<s-1 := by omega
    have hgt : 1 < s := by omega
    norm_num [pivot,majority,h0,hp,hn,h1,h2,hgt]
  · have h1 : s+1<0 := by omega
    have h2 : s-1<0 := by omega
    have h3 : ¬0<s+1 := by omega
    have h4 : ¬0<s-1 := by omega
    have hnot : ¬1 < s := by omega
    norm_num [pivot,majority,h0,hp,hn,h1,h2,h3,h4,hnot]

theorem even_pivot (m k : ℕ) :
    pivot (2*(k:ℤ)-2*(m:ℤ))=if k=m then 1 else 0 := by
  rw [pivot_formula]
  by_cases h : k=m
  · subst k; simp
  · have hz : 2*(k:ℤ)-2*(m:ℤ)≠0 := by omega
    have hp : 2*(k:ℤ)-2*(m:ℤ)≠1 := by omega
    have hn : 2*(k:ℤ)-2*(m:ℤ)≠ -1 := by omega
    simp [hz,hp,hn,h]

theorem odd_pivot (m k : ℕ) :
    pivot (2*(k:ℤ)-(2*(m:ℤ)+1))=
      (if k=m then (1:ℝ)/2 else 0)+(if k=m+1 then 1/2 else 0) := by
  rw [pivot_formula]
  have hz : 2*(k:ℤ)-(2*(m:ℤ)+1)≠0 := by omega
  by_cases h : k=m
  · subst k
    have he : 2*(m:ℤ)-(2*(m:ℤ)+1)= -1 := by ring
    simp [he]
  · by_cases h' : k=m+1
    · subst k
      have he : 2*((m+1:ℕ):ℤ)-(2*(m:ℤ)+1)=1 := by push_cast; ring
      have hne : m+1≠m := by omega
      rw [he]
      norm_num [hne]
    · have hp : 2*(k:ℤ)-(2*(m:ℤ)+1)≠1 := by omega
      have hn : 2*(k:ℤ)-(2*(m:ℤ)+1)≠ -1 := by omega
      simp [hz,hp,hn,h,h']

-- Exact binomial numerator for the even number of other coordinates.
theorem binomial_even (m : ℕ) :
    (∑ k ∈ Finset.range (2*m+1), (Nat.choose (2*m) k:ℝ)*
      pivot (2*(k:ℤ)-2*(m:ℤ)))=(Nat.choose (2*m) m:ℝ) := by
  simp only [even_pivot,mul_ite,mul_one,mul_zero]
  have hm : m∈Finset.range (2*m+1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single m]
  · simp
  · intro k _ h; simp [h]
  · intro h; exact (h hm).elim

-- In the odd case both near-tie counts contribute half, and their
-- binomial coefficients coincide by exact symmetry.
theorem binomial_odd (m : ℕ) :
    (∑ k ∈ Finset.range (2*m+2), (Nat.choose (2*m+1) k:ℝ)*
      pivot (2*(k:ℤ)-(2*(m:ℤ)+1)))=(Nat.choose (2*m+1) m:ℝ) := by
  classical
  have ha : m∈Finset.range (2*m+2) := Finset.mem_range.mpr (by omega)
  have hb : m+1∈Finset.range (2*m+2) := Finset.mem_range.mpr (by omega)
  simp only [odd_pivot,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
  have A : (∑ k ∈ Finset.range (2*m+2),
      if k=m then (Nat.choose (2*m+1) k:ℝ)*(1/2) else 0)=
      (Nat.choose (2*m+1) m:ℝ)*(1/2) := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ h; simp [h]
    · intro h; exact (h ha).elim
  have B : (∑ k ∈ Finset.range (2*m+2),
      if k=m+1 then (Nat.choose (2*m+1) k:ℝ)*(1/2) else 0)=
      (Nat.choose (2*m+1) (m+1):ℝ)*(1/2) := by
    rw [Finset.sum_eq_single (m+1)]
    · simp
    · intro k _ h; simp [h]
    · intro h; exact (h hb).elim
  rw [A,B,Nat.choose_symm_half]
  ring

-- Explicit finite-pair expectation, before replacing the distribution of
-- remaining fair signs by its binomial count distribution.
theorem paired_coordinate_moment {S : Type*} [Fintype S] (p : S → ℝ) (score : S → ℤ) :
    (∑ s,p s*(majority (score s+1)-majority (score s-1))/2)=
      ∑ s,p s*pivot (score s) := by
  apply Finset.sum_congr rfl
  intro s _
  unfold pivot
  ring

end RC136Majority
