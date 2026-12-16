import Formal.RC136Majority
import Formal.GeneralFeasibility

set_option autoImplicit false
open scoped BigOperators
namespace RC139

-- A uniform sign vector is a uniform subset of the coordinate set.
-- The exact multiplicity of each count is now tied to actual subsets.
theorem count_fiber {I : Type*} [DecidableEq I] (s : Finset I) (k : ℕ) :
    ((s.powerset.filter (fun t => t.card=k)).card)=Nat.choose s.card k := by
  rw [← Finset.powersetCard_eq_filter,Finset.card_powersetCard]

theorem uniform_count {I : Type*} [DecidableEq I] (s : Finset I) (k : ℕ) :
    ((s.powerset.filter (fun t => t.card=k)).card:ℝ)/(s.powerset.card:ℝ)=
      (Nat.choose s.card k:ℝ)/(2:ℝ)^s.card := by
  rw [count_fiber,Finset.card_powerset]
  push_cast
  rfl

-- Conditional on the remaining subset of positive coordinates, pair the
-- two choices for the distinguished coordinate.
theorem subset_pivot_sum {I : Type*} [DecidableEq I] (s : Finset I) (f : ℕ → ℝ) :
    (∑ t ∈ s.powerset,f t.card)=
      ∑ k ∈ Finset.range (s.card+1),(Nat.choose s.card k:ℝ)*f k := by
  classical
  rw [Finset.powerset_card_disjiUnion,Finset.sum_disjiUnion]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ t ∈ s.powersetCard k,f k := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_powersetCard.mp ht).2]
    _ = _ := by simp [Finset.card_powersetCard]

-- The count law and the majority pivot identity combine without a
-- hypothetical binomial mass input.
theorem uniform_pivot_even {I : Type*} [DecidableEq I] (s : Finset I) (m : ℕ)
    (hs : s.card=2*m) :
    (∑ t ∈ s.powerset,RC136Majority.pivot (2*(t.card:ℤ)-2*(m:ℤ)))=
      (Nat.choose (2*m) m:ℝ) := by
  rw [subset_pivot_sum s (fun k : ℕ => RC136Majority.pivot (2*(k:ℤ)-2*(m:ℤ))),hs]
  exact RC136Majority.binomial_even m

theorem uniform_pivot_odd {I : Type*} [DecidableEq I] (s : Finset I) (m : ℕ)
    (hs : s.card=2*m+1) :
    (∑ t ∈ s.powerset,RC136Majority.pivot (2*(t.card:ℤ)-(2*(m:ℤ)+1)))=
      (Nat.choose (2*m+1) m:ℝ) := by
  rw [subset_pivot_sum s (fun k : ℕ => RC136Majority.pivot (2*(k:ℤ)-(2*(m:ℤ)+1))),hs]
  convert RC136Majority.binomial_odd m using 1 <;> omega

end RC139
