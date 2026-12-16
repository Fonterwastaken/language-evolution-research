import Formal.Extremality
import Formal.ReviewClosure

set_option autoImplicit false
open scoped BigOperators
namespace RC107

-- The actual cell multiset, retaining size and both positive counts.
def cellTypes (p : RC105.Parts) : List (ℕ × ℕ × ℕ) :=
  p.flatten.map (fun c => (c.length,RC102.countLabel c [1,2] true,RC102.countLabel c [1,3] true))
def alignedA : List (ℕ × ℕ × ℕ) := [(2,1,1),(2,1,1),(2,1,1),(2,2,1),(1,0,0),(1,0,1),(1,0,0),(1,1,1)]
def alignedB : List (ℕ × ℕ × ℕ) := [(2,1,1),(2,1,1),(2,1,1),(2,2,1),(1,0,0),(1,0,1),(1,0,1),(1,1,0)]

theorem aligned_cells : List.Perm (cellTypes RC102.PA) alignedA ∧ List.Perm (cellTypes RC102.PB) alignedB := by decide

-- Noisy count for a cell with size s and k positive scenes.
noncomputable def noisyCount (e : ℝ) (s k : ℕ) (t : Bool) : ℝ :=
  if t then (1-e)*k+e*(s-k : ℝ) else e*k+(1-e)*(s-k : ℝ)

theorem noisyCount_sum (e : ℝ) (s k : ℕ) : noisyCount e s k true + noisyCount e s k false = s := by
  simp [noisyCount] <;> ring

-- Explicit extra-cell comparison. A has two equal-label cells; B has opposite-label cells.
-- The first 12 outcomes of the aligned experiments are shared. Extra outcomes 0,1
-- belong to cell 6 and 2,3 to cell 7 (negative,positive label respectively).
noncomputable def extraA (e : ℝ) (y : Fin 4) : ℝ := ![(1-e)/12,e/12,e/12,(1-e)/12] y
noncomputable def extraB (e : ℝ) (h : Bool) (y : Fin 4) : ℝ :=
  if h then ![e/12,(1-e)/12,(1-e)/12,e/12] y else ![(1-e)/12,e/12,e/12,(1-e)/12] y
noncomputable def reset (e : ℝ) (y : Fin 4) : ℝ := ![(1-e)/2,e/2,e/2,(1-e)/2] y

theorem extra_rows (e : ℝ) (h : Bool) : (∑ y, extraB e h y) = 1/6 := by
  cases h <;> simp [extraB, Fin.sum_univ_succ] <;> ring

theorem reset_rows (e : ℝ) : ∑ y, reset e y = 1 := by
  simp [reset, Fin.sum_univ_succ] <;> ring

theorem reset_nonnegative (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) (y : Fin 4) : 0 ≤ reset e y := by
  fin_cases y <;> simp [reset] <;> linarith

theorem extra_garble (e : ℝ) (h : Bool) (z : Fin 4) :
    ∑ y, extraB e h y * reset e z = extraA e z := by
  rw [← Finset.sum_mul, extra_rows]
  fin_cases z <;> simp [reset,extraA] <;> ring

-- A tagged sum of channels: keep common outcomes, reset only the extra outcomes.
noncomputable def taggedGarble {C : Type*} [DecidableEq C] (e : ℝ) : C ⊕ Fin 4 → C ⊕ Fin 4 → ℝ
  | .inl x, .inl z => if x = z then 1 else 0
  | .inr _, .inr z => reset e z
  | _, _ => 0

theorem tagged_nonnegative {C : Type*} [DecidableEq C] (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1)
    (x z : C ⊕ Fin 4) : 0 ≤ taggedGarble e x z := by
  cases x <;> cases z <;> simp [taggedGarble,reset_nonnegative e he he'] <;> split_ifs <;> norm_num

theorem tagged_rows {C : Type*} [Fintype C] [DecidableEq C] (e : ℝ) (x : C ⊕ Fin 4) :
    ∑ z, taggedGarble e x z = 1 := by
  cases x <;> rw [Fintype.sum_sum_type] <;> simp [taggedGarble,reset_rows]

noncomputable def channelA {C : Type*} (common : Bool → C → ℝ) (e : ℝ) (h : Bool) : C ⊕ Fin 4 → ℝ
  | .inl y => common h y
  | .inr y => extraA e y
noncomputable def channelB {C : Type*} (common : Bool → C → ℝ) (e : ℝ) (h : Bool) : C ⊕ Fin 4 → ℝ
  | .inl y => common h y
  | .inr y => extraB e h y

theorem tagged_dominance {C : Type*} [Fintype C] [DecidableEq C]
    (common : Bool → C → ℝ) (e : ℝ) (h : Bool) (z : C ⊕ Fin 4) :
    ∑ y, channelB common e h y * taggedGarble e y z = channelA common e h z := by
  cases z <;> rw [Fintype.sum_sum_type]
  · simp [channelB,channelA,taggedGarble, mul_ite]
  · simpa [channelB,channelA,taggedGarble] using extra_garble e h _

-- Derive the tagged channel from the concrete eight cell types, not from
-- independent arbitrary common rows. Fin 6 carries the common cells.
def commonTypes : Fin 6 → ℕ × ℕ × ℕ := ![(2,1,1),(2,1,1),(2,1,1),(2,2,1),(1,0,0),(1,0,1)]
noncomputable def commonRows (e : ℝ) (h : Bool) (y : Fin 6 × Bool) : ℝ :=
  let c := commonTypes y.1
  noisyCount e c.1 (if h then c.2.2 else c.2.1) y.2 / 12
def alignedVecA : Fin 8 → ℕ × ℕ × ℕ := ![(2,1,1),(2,1,1),(2,1,1),(2,2,1),(1,0,0),(1,0,1),(1,0,0),(1,1,1)]
def alignedVecB : Fin 8 → ℕ × ℕ × ℕ := ![(2,1,1),(2,1,1),(2,1,1),(2,2,1),(1,0,0),(1,0,1),(1,0,1),(1,1,0)]

theorem aligned_vectors : List.ofFn alignedVecA = alignedA ∧ List.ofFn alignedVecB = alignedB := by decide

noncomputable def alignedRows (cs : Fin 8 → ℕ × ℕ × ℕ) (e : ℝ) (h : Bool) (y : Fin 8 × Bool) : ℝ :=
  let c := cs y.1
  noisyCount e c.1 (if h then c.2.2 else c.2.1) y.2 / 12

def alignIndex : (Fin 6 × Bool) ⊕ Fin 4 → Fin 8 × Bool
  | .inl y => (⟨y.1.val, lt_trans y.1.isLt (by decide : 6 < 8)⟩,y.2)
  | .inr y => (![6,6,7,7] y, ![false,true,false,true] y)

theorem aligned_likelihood_A (e : ℝ) (h : Bool) (y : (Fin 6 × Bool) ⊕ Fin 4) :
    alignedRows alignedVecA e h (alignIndex y) = channelA (commonRows e) e h y := by
  cases y with
  | inl z =>
    obtain ⟨i,t⟩ := z
    fin_cases i <;> cases t <;> cases h <;> simp [alignedRows,alignedVecA,alignIndex,channelA,commonRows,commonTypes,noisyCount] <;> ring
  | inr z => fin_cases z <;> cases h <;> simp [alignedRows,alignedVecA,alignIndex,channelA,extraA,noisyCount] <;> ring

theorem aligned_likelihood_B (e : ℝ) (h : Bool) (y : (Fin 6 × Bool) ⊕ Fin 4) :
    alignedRows alignedVecB e h (alignIndex y) = channelB (commonRows e) e h y := by
  cases y with
  | inl z =>
    obtain ⟨i,t⟩ := z
    fin_cases i <;> cases t <;> cases h <;> simp [alignedRows,alignedVecB,alignIndex,channelB,commonRows,commonTypes,noisyCount] <;> ring
  | inr z => fin_cases z <;> cases h <;> simp [alignedRows,alignedVecB,alignIndex,channelB,extraB,noisyCount] <;> ring


-- Arbitrary prior, decision utility and stochastic decision rule: pullback through garbling.
theorem decision_pullback {H X Y A : Type*} [Fintype H] [Fintype X] [Fintype Y] [Fintype A]
    (π : H → ℝ) (P : H → X → ℝ) (G : X → Y → ℝ) (D : Y → A → ℝ) (u : H → A → ℝ) :
    (∑ h, ∑ y, ∑ a, π h*(∑ x, P h x*G x y)*D y a*u h a) =
    ∑ h, ∑ x, ∑ a, π h*P h x*(∑ y, G x y*D y a)*u h a := by
  apply Finset.sum_congr rfl
  intro h _
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ y, ∑ x, ∑ a, π h*P h x*G x y*D y a*u h a := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ x, ∑ y, ∑ a, π h*P h x*G x y*D y a*u h a := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro y _
      ring

-- Exact BSC posterior moment: no division by a zero evidence marginal.
noncomputable def evidence (p e : ℝ) : ℝ := e+(1-2*e)*p

theorem evidence_interior (p e : ℝ) (hp : 0 < p) (hp' : p < 1) (he : 0 ≤ e) (he' : e ≤ 1/2) :
    0 < evidence p e ∧ evidence p e < 1 := by
  unfold evidence
  have h1 := mul_nonneg (sub_nonneg.mpr (show 2*e ≤ 1 by linarith)) (le_of_lt hp)
  have h2 := mul_nonneg (sub_nonneg.mpr (show 2*e ≤ 1 by linarith)) (sub_nonneg.mpr (le_of_lt hp'))
  by_cases h : e=0
  · subst e; simpa [evidence] using And.intro hp hp'
  · have hh : 0 < e := lt_of_le_of_ne he (Ne.symm h)
    constructor <;> nlinarith only [h1,h2,hh]

theorem bsc_collision_gap (p e : ℝ) (hz : 0 < evidence p e) (hz' : evidence p e < 1) :
    ((p*(1-e))^2+((1-p)*e)^2)/evidence p e +
      ((p*e)^2+((1-p)*(1-e))^2)/(1-evidence p e) - (p^2+(1-p)^2) =
      2*p^2*(1-p)^2*(1-2*e)^2/(evidence p e*(1-evidence p e)) := by
  have h0 := ne_of_gt hz
  have h1 := ne_of_gt (sub_pos.mpr hz')
  field_simp [h0,h1] <;> unfold evidence <;> ring

theorem strict_noisy_return (p e : ℝ) (hp : 0 < p) (hp' : p < 1) (he : 0 ≤ e) (he' : e < 1/2) :
    0 < p^2*(1-p)^2*(1-2*e)^2/(3*evidence p e*(1-evidence p e)) := by
  obtain ⟨hz,hz'⟩ := evidence_interior p e hp hp' he (le_of_lt he')
  exact div_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (ne_of_gt hp)) (sq_pos_of_ne_zero (ne_of_gt (sub_pos.mpr hp')))) (sq_pos_of_ne_zero (show 1-2*e ≠ 0 by linarith)))
    (mul_pos (mul_pos (by norm_num) hz) (sub_pos.mpr hz'))

-- Two-bit correlated noise: sign parity is a free parameter subject to Frechet bounds.
theorem parity_feasible (r t : ℝ) (hr : 0 ≤ r) :
    (0 ≤ 1-2*r+t ∧ 0 ≤ 1-t ∧ 0 ≤ 1+2*r+t) ↔ 2*r-1 ≤ t ∧ t ≤ 1 := by
  constructor <;> intro h
  · exact ⟨by linarith [h.1],by linarith [h.2.1]⟩
  · exact ⟨by linarith [h.1],by linarith [h.2],by linarith [h.1]⟩

theorem parity_square_bounds (r t : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 2*r-1 ≤ t) (ht' : t ≤ 1) :
    (max 0 (2*r-1))^2 ≤ t^2 ∧ t^2 ≤ 1 := by
  have hlo : -1 ≤ t := by linarith
  constructor
  · rcases le_total (2*r-1) 0 with h|h
    · rw [max_eq_left h]; simpa using sq_nonneg t
    · rw [max_eq_right h]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t+(2*r-1) by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1+t by linarith)]

-- Perturbation recurrence: exact geometric bound, without a positivity assumption on epsilon beyond the stated one.
theorem finite_horizon_stability (d : ℕ → ℝ) (k e : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (he : 0 ≤ e) (h0 : d 0 = 0) (hrec : ∀ n, d (n+1) ≤ (1-k)*d n+e) (n : ℕ) :
    k*d n ≤ e*(1-(1-k)^n) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left (hrec n) hk
    have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hk')
    rw [pow_succ]
    nlinarith only [h1,h2]

end RC107
