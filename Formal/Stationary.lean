import Formal.Channel

set_option autoImplicit false
open scoped BigOperators
namespace RC107Stationary

noncomputable def step {H : Type*} [Fintype H] (K : H → H → ℝ) (p : H → ℝ) (j : H) : ℝ := ∑ i, p i*K i j
noncomputable def residual {H : Type*} [Fintype H] (K : H → H → ℝ) (p : H → ℝ) : ℝ := ∑ j, |step K p j-p j|

theorem step_simplex {H : Type*} [Fintype H] (K : H → H → ℝ) (p : H → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hr : ∀ i, ∑ j, K i j = 1)
    (hp : p ∈ stdSimplex ℝ H) : step K p ∈ stdSimplex ℝ H := by
  change (∀ i, 0 ≤ p i) ∧ (∑ i, p i)=1 at hp
  change (∀ j, 0 ≤ step K p j) ∧ (∑ j, step K p j)=1
  constructor
  · intro j
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp.1 i) (hK i j))
  · unfold step
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hr,mul_one,hp.2]

theorem residual_contraction {H : Type*} [Fintype H] (K : H → H → ℝ) (p r : H → ℝ) (e : ℝ)
    (hr : ∑ j, r j = 1) (hK : ∀ i, ∑ j, K i j = 1) (hm : ∀ i j, e*r j ≤ K i j)
    (hp : ∑ i, p i = 1) : residual K (step K p) ≤ (1-e)*residual K p := by
  have hs : ∑ j, step K p j = 1 := by
    unfold step
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hK,mul_one,hp]
  have hd : (∑ i, (step K p i-p i)) = 0 := by rw [Finset.sum_sub_distrib,hs,hp,sub_self]
  have h := RC102.minorization_contraction K r (fun i => step K p i-p i) e hr hK hm hd
  have he (j : H) : (∑ i, (step K p i-p i)*K i j) = step K (step K p) j-step K p j := by
    simp only [step,sub_mul,Finset.sum_sub_distrib]
  unfold residual
  simpa only [he] using h

-- Existence by minimizing residual on the compact probability simplex; strict
-- contraction forces the minimum to be zero. No stationarity hypothesis.
theorem stationary_exists {H : Type*} [Fintype H] (K : H → H → ℝ) (r : H → ℝ) (e : ℝ)
    (he : 0 < e) (hr : r ∈ stdSimplex ℝ H) (hK : ∀ i j, 0 ≤ K i j)
    (hrows : ∀ i, ∑ j, K i j = 1) (hm : ∀ i j, e*r j ≤ K i j) :
    ∃ p : H → ℝ, p ∈ stdSimplex ℝ H ∧ RC98.Stationary K p := by
  have hcont : Continuous (residual K) := by
    unfold residual step
    fun_prop
  have hcompact : IsCompact (stdSimplex ℝ H) := by
    first | exact isCompact_stdSimplex | exact isCompact_stdSimplex H | exact isCompact_stdSimplex ℝ H
  obtain ⟨p,hp,hmin⟩ := hcompact.exists_isMinOn ⟨r,hr⟩ hcont.continuousOn
  have hstep := step_simplex K p hK hrows hp
  have hle : residual K p ≤ residual K (step K p) := hmin hstep
  have hp1 : ∑ i, p i = 1 := hp.2
  have hr1 : ∑ i, r i = 1 := hr.2
  have hc := residual_contraction K p r e hr1 hrows hm hp1
  have hn : 0 ≤ residual K p := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hz : residual K p = 0 := by
    by_contra h
    have ht := mul_pos he (lt_of_le_of_ne hn (Ne.symm h))
    nlinarith only [hc,hle,ht]
  refine ⟨p,hp,?_⟩
  intro j
  have hj : |step K p j-p j| ≤ residual K p := by
    exact Finset.single_le_sum (f := fun i => |step K p i-p i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  rw [hz] at hj
  have h0 := le_antisymm hj (abs_nonneg _)
  exact (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm

theorem stationary_exists_unique {H : Type*} [Fintype H] (K : H → H → ℝ) (r : H → ℝ) (e : ℝ)
    (he : 0 < e) (hr : r ∈ stdSimplex ℝ H) (hK : ∀ i j, 0 ≤ K i j)
    (hrows : ∀ i, ∑ j, K i j = 1) (hm : ∀ i j, e*r j ≤ K i j) :
    ∃! p : H → ℝ, p ∈ stdSimplex ℝ H ∧ RC98.Stationary K p := by
  obtain ⟨p,hp,hs⟩ := stationary_exists K r e he hr hK hrows hm
  refine ⟨p,⟨hp,hs⟩,?_⟩
  intro q hq
  exact RC102.minorization_unique K r q p e he hr.2 hrows hm hq.1.2 hp.2 hq.2 hs

end RC107Stationary
