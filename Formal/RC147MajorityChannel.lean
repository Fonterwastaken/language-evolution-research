import Formal.RC139CountLaw
import Formal.GeneralFeasibility

set_option autoImplicit false
open scoped BigOperators symmDiff
namespace RC147
open RC136Majority

-- The actual uniform sign cube, represented by subsets.
noncomputable def coord {I : Type*} [DecidableEq I] (x : Finset I) (i : I) : ℝ :=
  if i ∈ x then 1 else -1

def score {I : Type*} [Fintype I] (x : Finset I) : ℤ :=
  2*(x.card:ℤ)-(Fintype.card I:ℤ)

noncomputable def strength (I : Type*) [Fintype I] : ℝ :=
  2*(Nat.choose (Fintype.card I-1) ((Fintype.card I-1)/2):ℝ) /
    (Fintype.card (Finset I):ℝ)

noncomputable def prior (I : Type*) [Fintype I] (_ : Finset I) : ℝ :=
  1/(Fintype.card (Finset I):ℝ)

theorem majority_neg (s : ℤ) : majority (-s)= -majority s := by
  by_cases hp : 0 < s
  · have hn : -s < 0 := by omega
    have hh : ¬0 < -s := by omega
    norm_num [majority,hp,hn,hh,le_of_lt hp]
  · by_cases hn : s < 0
    · have hpos : 0 < -s := by omega
      norm_num [majority,hp,hn,hpos]
    · have hz : s=0 := by omega
      subst s
      norm_num [majority]

theorem majority_range (s : ℤ) : -1 ≤ majority s ∧ majority s ≤ 1 := by
  unfold majority
  split_ifs <;> norm_num

theorem pivot_sum {I : Type*} [DecidableEq I] (s : Finset I) :
    (∑ t ∈ s.powerset,pivot (2*(t.card:ℤ)-(s.card:ℤ)))=
      (Nat.choose s.card (s.card/2):ℝ) := by
  let m := s.card/2
  have hc : s.card=2*m ∨ s.card=2*m+1 := by dsimp [m]; omega
  rcases hc with h|h
  · calc
      _ = ∑ t ∈ s.powerset,pivot (2*(t.card:ℤ)-2*(m:ℤ)) := by
        apply Finset.sum_congr rfl
        intro t _
        have hh : (s.card:ℤ)=2*(m:ℤ) := by exact_mod_cast h
        rw [hh]
      _ = (Nat.choose (2*m) m:ℝ) := RC139.uniform_pivot_even s m h
      _ = _ := by rw [← h]
  · calc
      _ = ∑ t ∈ s.powerset,pivot (2*(t.card:ℤ)-(2*(m:ℤ)+1)) := by
        apply Finset.sum_congr rfl
        intro t _
        have hh : (s.card:ℤ)=2*(m:ℤ)+1 := by exact_mod_cast h
        rw [hh]
      _ = (Nat.choose (2*m+1) m:ℝ) := RC139.uniform_pivot_odd s m h
      _ = _ := by rw [← h]

-- Exact coordinate moment; pairs of subsets differing in the coordinate
-- contribute twice the pivot. No binomial-distribution hypothesis.
theorem cube_moment {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    (∑ x : Finset I,majority (score x)*coord x i)=
      2*(Nat.choose (Fintype.card I-1) ((Fintype.card I-1)/2):ℝ) := by
  classical
  let s : Finset I := Finset.univ.erase i
  have hi : i ∉ s := by simp [s]
  have hu : insert i s=(Finset.univ : Finset I) := by simp [s]
  have hn : Fintype.card I=s.card+1 := by
    calc
      _ = (insert i s).card := by rw [hu,Finset.card_univ]
      _ = _ := Finset.card_insert_of_not_mem hi
  have hcard : s.card=Fintype.card I-1 := by omega
  calc
    _ = ∑ t ∈ (insert i s).powerset,majority (score t)*coord t i := by
      rw [hu,Finset.powerset_univ]
    _ = 2*(∑ t ∈ s.powerset,pivot (2*(t.card:ℤ)-(s.card:ℤ))) := by
      rw [Finset.sum_powerset_insert hi,← Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have hti : i ∉ t := fun h => hi (Finset.mem_powerset.mp ht h)
      have hct := Finset.card_insert_of_not_mem hti
      have h1 : score t=2*(t.card:ℤ)-(s.card:ℤ)-1 := by
        unfold score
        rw [hn]
        push_cast
        ring
      have h2 : score (insert i t)=2*(t.card:ℤ)-(s.card:ℤ)+1 := by
        unfold score
        rw [hn,hct]
        push_cast
        ring
      rw [h1,h2]
      simp only [coord,if_neg hti,Finset.mem_insert_self,if_true,pivot]
      ring
    _ = _ := by rw [pivot_sum,hcard]

noncomputable def complementEquiv (I : Type*) [Fintype I] [DecidableEq I] :
    Finset I ≃ Finset I :=
  ⟨fun x => xᶜ,fun x => xᶜ,by intro x; simp,by intro x; simp⟩

theorem score_compl {I : Type*} [Fintype I] [DecidableEq I] (x : Finset I) :
    score xᶜ= -score x := by
  unfold score
  rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ x)]
  ring

theorem coord_compl {I : Type*} [Fintype I] [DecidableEq I] (x : Finset I) (i : I) :
    coord xᶜ i= -coord x i := by
  by_cases h : i ∈ x <;> norm_num [coord,h]

theorem cube_center {I : Type*} [Fintype I] [DecidableEq I] :
    (∑ x : Finset I,majority (score x))=0 := by
  have h := (complementEquiv I).sum_comp (fun x => majority (score x))
  change (∑ x : Finset I,majority (score xᶜ))=∑ x : Finset I,majority (score x) at h
  simp only [score_compl,majority_neg,Finset.sum_neg_distrib] at h
  linarith

theorem coord_center {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    (∑ x : Finset I,coord x i)=0 := by
  have h := (complementEquiv I).sum_comp (fun x => coord x i)
  change (∑ x : Finset I,coord xᶜ i)=∑ x : Finset I,coord x i at h
  simp only [coord_compl,Finset.sum_neg_distrib] at h
  linarith

-- v stores the negative coordinates of a cut direction.
noncomputable def direction {I : Type*} [DecidableEq I] (v : Finset I) (i : I) : ℝ :=
  -coord v i

theorem gauge_twice {I : Type*} [DecidableEq I] (v x : Finset I) :
    (x ∆ v) ∆ v=x := by
  ext i
  by_cases hx : i ∈ x <;> by_cases hv : i ∈ v <;>
    simp [Finset.mem_symmDiff,hx,hv]

noncomputable def gaugeEquiv {I : Type*} [DecidableEq I] (v : Finset I) :
    Finset I ≃ Finset I :=
  ⟨fun x => x ∆ v,fun x => x ∆ v,gauge_twice v,gauge_twice v⟩

theorem gauge_coord {I : Type*} [DecidableEq I] (v x : Finset I) (i : I) :
    coord (x ∆ v) i=direction v i*coord x i := by
  by_cases hx : i ∈ x <;> by_cases hv : i ∈ v <;>
    norm_num [coord,direction,Finset.mem_symmDiff,hx,hv]

theorem gauge_center {I : Type*} [Fintype I] [DecidableEq I] (v : Finset I) :
    (∑ x : Finset I,majority (score (x ∆ v)))=0 := by
  calc
    _ = ∑ x : Finset I,majority (score x) :=
      (gaugeEquiv v).sum_comp (fun x => majority (score x))
    _ = 0 := cube_center

theorem gauge_moment {I : Type*} [Fintype I] [DecidableEq I] (v : Finset I) (i : I) :
    (∑ x : Finset I,majority (score (x ∆ v))*coord x i)=
      direction v i*(2*(Nat.choose (Fintype.card I-1) ((Fintype.card I-1)/2):ℝ)) := by
  calc
    _ = ∑ x : Finset I,majority (score ((x ∆ v) ∆ v))*coord (x ∆ v) i :=
      ((gaugeEquiv v).sum_comp (fun x => majority (score (x ∆ v))*coord x i)).symm
    _ = direction v i*(∑ x : Finset I,majority (score x)*coord x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [gauge_twice,gauge_coord]
      ring
    _ = _ := by rw [cube_moment]

theorem strength_positive (I : Type*) [Fintype I] : 0 < strength I := by
  have hp : 0 < Nat.choose (Fintype.card I-1) ((Fintype.card I-1)/2) :=
    Nat.choose_pos (by omega)
  unfold strength
  have hn : 0 < (Fintype.card (Finset I):ℝ) := by exact_mod_cast Fintype.card_pos (α:=Finset I)
  positivity

noncomputable def bitSign (b : Bool) : ℝ := if b then 1 else -1
noncomputable def outputWeight {I : Type*} (μ : Finset I → ℝ)
    (y : Finset I × Bool) : ℝ := μ y.1/2
noncomputable def witness {I : Type*} [Fintype I] [DecidableEq I]
    (y : Finset I × Bool) (x : Finset I) : ℝ :=
  bitSign y.2*majority (score (x ∆ y.1))

-- This is an actual stochastic channel on the entire finite independent-sign
-- state space, for every distribution of cut directions and every allowed theta.
theorem majority_channel {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Finset I → ℝ) (θ : ℝ) (hμ : ∀ v,0 ≤ μ v) (hs : ∑ v,μ v=1)
    (hθ : 0 ≤ θ) (hmax : θ ≤ strength I) :
    ∃ Q : Finset I → (Finset I × Bool) → ℝ,
      (∀ x y,0 ≤ Q x y) ∧ (∀ x,∑ y,Q x y=1) ∧
      (∀ y,∑ x,prior I x*Q x y=outputWeight μ y) ∧
      (∀ y i,∑ x,prior I x*Q x y*coord x i=
        outputWeight μ y*(θ*(bitSign y.2*direction y.1 i))) := by
  classical
  have hc : 0 < strength I := strength_positive I
  have hp : (Fintype.card (Finset I):ℝ)≠0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos (α:=Finset I)))
  have hp1 : ∑ x,prior I x=1 := by
    simp [prior,hp]
  have hw : ∀ y,0 ≤ outputWeight μ y := fun y => div_nonneg (hμ y.1) (by norm_num)
  have hw1 : ∑ y,outputWeight μ y=1 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ v, μ v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Fintype.sum_bool]
        simp [outputWeight] <;> ring
      _ = 1 := hs
  have hf (i : I) : ∑ x,prior I x*coord x i=0 := by
    unfold prior
    rw [← Finset.mul_sum,coord_center,mul_zero]
  have hk1 (y : Finset I × Bool) : ∑ x,prior I x*witness y x=0 := by
    calc
      _ = (1/(Fintype.card (Finset I):ℝ))*bitSign y.2*
          (∑ x : Finset I,majority (score (x ∆ y.1))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        unfold prior witness
        ring
      _ = 0 := by rw [gauge_center,mul_zero]
  have hk2 (x : Finset I) : ∑ y,outputWeight μ y*witness y x=0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro v _
    rw [Fintype.sum_bool]
    simp [outputWeight,witness,bitSign] <;> ring
  have hk3 (y : Finset I × Bool) (i : I) :
      ∑ x,prior I x*witness y x*coord x i=
        strength I*(bitSign y.2*direction y.1 i) := by
    calc
      _ = (1/(Fintype.card (Finset I):ℝ))*bitSign y.2*
          (∑ x : Finset I,majority (score (x ∆ y.1))*coord x i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        unfold prior witness
        ring
      _ = _ := by rw [gauge_moment]; unfold strength; ring
  have ht0 : 0 ≤ θ/strength I := div_nonneg hθ (le_of_lt hc)
  have ht1 : θ/strength I ≤ 1 := (div_le_iff₀ hc).2 (by simpa using hmax)
  have hnon (y : Finset I × Bool) (x : Finset I) :
      0 ≤ 1+(θ/strength I)*witness y x := by
    have h := majority_range (score (x ∆ y.1))
    have hb : -1 ≤ witness y x := by
      cases hy : y.2 <;> simp [witness,bitSign,hy] <;> linarith [h.1,h.2]
    have H := mul_le_mul_of_nonneg_left hb ht0
    linarith
  obtain ⟨hq,hr,hm,hv⟩ := RC108Feasibility.perturb_feasible (prior I) (outputWeight μ)
    coord (fun y i => strength I*(bitSign y.2*direction y.1 i)) witness
    (θ/strength I) hp1 hw hw1 hf hk1 hk2 hk3 hnon
  refine ⟨RC108Feasibility.perturb (outputWeight μ) witness (θ/strength I),
    hq,hr,hm,?_⟩
  intro y i
  rw [hv y i]
  field_simp [ne_of_gt hc] <;> ring

end RC147
