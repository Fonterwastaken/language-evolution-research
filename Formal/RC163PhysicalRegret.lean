import Formal.RC159ArbitraryFrontier
import Formal.RC125HiddenSeed

set_option autoImplicit false
open scoped BigOperators
namespace RC163

-- The actual Bayes gross regret of a binary action under finite observations.
noncomputable def regret {X Y : Type*} [Fintype X] [Fintype Y]
    (p pos neg : X → ℝ) (Q : X → Y → ℝ) : ℝ :=
  ∑ y,min (∑ x,p x*pos x*Q x y) (∑ x,p x*neg x*Q x y)

theorem min_scale (a b k : ℝ) (hk : 0≤k) :
    min (k*a) (k*b)=k*min a b := by
  by_cases h : a≤b
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h hk)]
  · have hh : b≤a := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right hh,min_eq_right (mul_le_mul_of_nonneg_left hh hk)]

-- Full-observation factorization makes Bayes regret exactly affine in a
-- hidden independent seed. No convexity relaxation is used.
theorem hidden_regret {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (p pos neg : X → ℝ) (w : S → ℝ) (Q : S → X → Y → ℝ)
    (a : S → Y → ℝ) (c : X → Y → ℝ)
    (hw : ∀ s,0≤w s) (ha : ∀ s y,0≤a s y)
    (h : ∀ s x y,Q s x y=a s y*c x y) :
    regret p pos neg (RC125.hidden w Q)=∑ s,w s*regret p pos neg (Q s) := by
  let L : (X → ℝ) → Y → ℝ := fun f y => ∑ x,p x*f x*c x y
  let k : Y → ℝ := fun y => ∑ s,w s*a s y
  have hm (f : X → ℝ) (y : Y) :
      (∑ x,p x*f x*RC125.hidden w Q x y)=k y*L f y := by
    unfold k L
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [RC125.factored_hidden w Q a c h]
    ring
  have hc (f : X → ℝ) (s : S) (y : Y) :
      (∑ x,p x*f x*Q s x y)=a s y*L f y := by
    unfold L
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [h]
    ring
  have hk (y : Y) : 0≤k y :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (hw s) (ha s y))
  unfold regret
  simp only [hm,hc,min_scale _ _ _ (hk _),min_scale _ _ _ (ha _ _)]
  calc
    _ = ∑ y,∑ s,w s*(a s y*min (L pos y) (L neg y)) := by
      apply Finset.sum_congr rfl
      intro y _
      unfold k
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = ∑ s,∑ y,w s*(a s y*min (L pos y) (L neg y)) := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

-- Exact transfer of an IsLeast certificate through multiplication by a
-- positive physical mass unit, including arbitrary discontinuities.
theorem scale_isLeast (S : Set ℝ) (v q : ℝ) (hq : 0<q)
    (h : IsLeast S v) : IsLeast {x : ℝ | ∃ z∈S,x=q*z} (q*v) := by
  refine ⟨⟨v,h.1,rfl⟩,?_⟩
  rintro x ⟨z,hz,rfl⟩
  exact mul_le_mul_of_nonneg_left (h.2 hz) (le_of_lt hq)

def PhysicalFeasible (r d w1 w2 w3 B q V : ℝ) : Prop :=
  ∃ v,RC159.ArbitraryFeasible r d w1 w2 w3 (B/q) v ∧ V=q*v

theorem physical_frontier (r d g w1 w2 w3 B q : ℝ)
    (hr : 1≤r) (hd : 0<d) (hd' : d≤1/6) (hg : 1/6≤g)
    (hge : g+d=min (1/3+2*d) (2/3-2*d))
    (hw1 : 0<w1) (hw2 : 0<w2) (hw3 : 0<w3)
    (hw13 : w3*d≤w1/6) (hw23 : w3*d≤w2/6) (hB : 0≤B) (hq : 0<q) :
    IsLeast {V : ℝ | PhysicalFeasible r d w1 w2 w3 B q V}
      (q*RC122.frontier d g w1 w2 w3 (B/q)) := by
  exact scale_isLeast _ _ q hq (RC159.exact_arbitrary_frontier r d g w1 w2 w3 (B/q)
    hr hd hd' hg hge hw1 hw2 hw3 hw13 hw23 (div_nonneg hB (le_of_lt hq)))

end RC163
