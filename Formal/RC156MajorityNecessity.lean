import Formal.RC147MajorityChannel
import Formal.ActionTV

set_option autoImplicit false
open scoped BigOperators
namespace RC156
open RC147 RC136Majority

theorem score_eq_sum {I : Type*} [Fintype I] [DecidableEq I] (x : Finset I) :
    (∑ i,coord x i)=(score x:ℝ) := by
  classical
  have hf : Finset.univ.filter (fun i : I => i∈x)=x := by
    ext i
    simp
  have h : (∑ i : I,if i∈x then (2:ℝ) else 0)=∑ i ∈ x,(2:ℝ) := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i : I => i∈x),(2:ℝ) := by
        rw [Finset.sum_filter]
      _ = _ := by rw [hf]
  calc
    _ = ∑ i : I,((if i∈x then (2:ℝ) else 0)-1) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈x <;> norm_num [coord,hi]
    _ = (∑ i ∈ x,(2:ℝ)) - ∑ i : I,(1:ℝ) := by
      rw [Finset.sum_sub_distrib,h]
    _ = _ := by simp [score] <;> ring

theorem majority_abs (z : ℤ) : majority z*(z:ℝ)=|(z:ℝ)| := by
  by_cases hp : 0<z
  · have h : 0<(z:ℝ) := by exact_mod_cast hp
    simp [majority,hp,abs_of_pos h]
  · by_cases hn : z<0
    · have h : (z:ℝ)<0 := by exact_mod_cast hn
      simp [majority,hp,hn,abs_of_neg h]
    · have hz : z=0 := by omega
      subst z
      norm_num [majority]

theorem uniform_majority_moment {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    (∑ x : Finset I,prior I x*majority (score x)*coord x i)=strength I := by
  calc
    _ = (1/(Fintype.card (Finset I):ℝ))*
        (∑ x : Finset I,majority (score x)*coord x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      unfold prior
      ring
    _ = _ := by rw [cube_moment]; unfold strength; ring

theorem uniform_abs_score {I : Type*} [Fintype I] [DecidableEq I] :
    (∑ x : Finset I,prior I x*|∑ i,coord x i|)=
      (Fintype.card I:ℝ)*strength I := by
  calc
    _ = ∑ x : Finset I,∑ i,prior I x*majority (score x)*coord x i := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum,score_eq_sum]
      rw [← majority_abs (score x)]
      ring
    _ = ∑ i,∑ x : Finset I,prior I x*majority (score x)*coord x i := Finset.sum_comm
    _ = _ := by simp [uniform_majority_moment]

-- Necessity for the actual independent uniform sign cube, not a supplied
-- bound on an abstract expectation. The output alphabet is arbitrary finite.
theorem common_sign_necessary {I Y : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype Y] (Q : Finset I → Y → ℝ)
    (w s : Y → ℝ) (θ : ℝ)
    (hQ : ∀ x y,0≤Q x y) (hr : ∀ x,∑ y,Q x y=1)
    (hw : ∑ y,w y=1) (hs : ∀ y,s y=1 ∨ s y= -1)
    (hm : ∀ y i,∑ x,prior I x*Q x y*coord x i=w y*(θ*s y)) :
    θ≤strength I := by
  have hvalue : (∑ y,∑ x : Finset I,(prior I x*Q x y)*(s y*(∑ i,coord x i)))=
      (Fintype.card I:ℝ)*θ := by
    calc
      _ = ∑ y,∑ x : Finset I,∑ i,s y*(prior I x*Q x y*coord x i) := by
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ y,∑ i,s y*(∑ x : Finset I,prior I x*Q x y*coord x i) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = ∑ y,w y*((Fintype.card I:ℝ)*θ) := by
        apply Finset.sum_congr rfl
        intro y _
        simp only [hm]
        rcases hs y with h|h <;> simp [h] <;> ring
      _ = _ := by rw [← Finset.sum_mul,hw,one_mul]
  have hbound : (∑ y,∑ x : Finset I,(prior I x*Q x y)*(s y*(∑ i,coord x i)))≤
      (Fintype.card I:ℝ)*strength I := by
    calc
      _ ≤ ∑ y,∑ x : Finset I,(prior I x*Q x y)*|∑ i,coord x i| := by
        apply Finset.sum_le_sum
        intro y _
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left
        · rcases hs y with h|h
          · rw [h,one_mul]; exact le_abs_self _
          · rw [h,neg_one_mul]; exact neg_le_abs _
        · exact mul_nonneg (by unfold prior; positivity) (hQ x y)
      _ = ∑ x : Finset I,prior I x*|∑ i,coord x i| := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        calc
          _ = (prior I x*|∑ i,coord x i|)*(∑ y,Q x y) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y _
            ring
          _ = _ := by rw [hr x,mul_one]
      _ = _ := uniform_abs_score
  rw [hvalue] at hbound
  have hn : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α:=I)
  exact le_of_mul_le_mul_left hbound hn

-- Exact labelled-TV law for soft labels (1+f)/2 and actual channel moments.
theorem posterior_tv {X Y I : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (Q : X → Y → ℝ) (f : X → I → ℝ)
    (w : Y → ℝ) (s : Y → I → ℝ) (θ : ℝ)
    (hw : ∀ y,0≤w y) (hθ : 0≤θ)
    (hs : ∀ y i,s y i=1 ∨ s y i= -1)
    (hm : ∀ y i,∑ x,p x*Q x y*f x i=w y*(θ*s y i))
    (i j : I) :
    RC103.labelledTV p Q (fun x => (1+f x i)/2) (fun x => (1+f x j)/2)=
      θ*(∑ y,if s y i=s y j then 0 else w y) := by
  classical
  have h (y : Y) :
      RC108.contrast p (fun x => (1+f x i)/2-(1+f x j)/2) (fun x => Q x y)=
        w y*(θ*(s y i-s y j))/2 := by
    unfold RC108.contrast
    calc
      _ = ((∑ x,p x*Q x y*f x i)-(∑ x,p x*Q x y*f x j))/2 := by
        rw [← Finset.sum_sub_distrib,Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [hm y i,hm y j]; ring
  rw [RC108TV.labelledTV_contrast,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [h]
  rcases hs y i with hi|hi <;> rcases hs y j with hj|hj <;>
    norm_num [hi,hj,abs_mul,abs_div,abs_of_nonneg (hw y),abs_of_nonneg hθ] <;> ring

-- Zero labelled-TV for every pair forces a common posterior sign on each
-- output of positive mass. Impossible outputs require no sign agreement.
theorem zero_profile_necessary {I Y : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype Y] (Q : Finset I → Y → ℝ)
    (w : Y → ℝ) (s : Y → I → ℝ) (θ : ℝ)
    (hQ : ∀ x y,0≤Q x y) (hr : ∀ x,∑ y,Q x y=1)
    (hw : ∀ y,0≤w y) (hw1 : ∑ y,w y=1) (hθ : 0<θ)
    (hs : ∀ y i,s y i=1 ∨ s y i= -1)
    (hm : ∀ y i,∑ x,prior I x*Q x y*coord x i=w y*(θ*s y i))
    (hz : ∀ i j,RC103.labelledTV (prior I) Q
      (fun x => (1+coord x i)/2) (fun x => (1+coord x j)/2)=0) :
    θ≤strength I := by
  classical
  let i₀ : I := Classical.choice inferInstance
  have hsame (y : Y) (i : I) (hy : 0<w y) : s y i=s y i₀ := by
    by_contra hn
    have H := hz i i₀
    rw [posterior_tv (prior I) Q coord w s θ hw (le_of_lt hθ) hs hm i i₀] at H
    have hsum := (mul_eq_zero.mp H).resolve_left (ne_of_gt hθ)
    have hle : (if s y i=s y i₀ then 0 else w y)≤
        ∑ z,if s z i=s z i₀ then 0 else w z :=
      Finset.single_le_sum (f := fun z : Y => if s z i=s z i₀ then (0:ℝ) else w z)
        (fun z _ => by change 0 ≤ (if s z i=s z i₀ then (0:ℝ) else w z); split_ifs <;> simp [hw z])
        (Finset.mem_univ y)
    rw [if_neg hn,hsum] at hle
    linarith
  apply common_sign_necessary Q w (fun y => s y i₀) θ hQ hr hw1 (fun y => hs y i₀)
  intro y i
  rw [hm]
  by_cases hy : w y=0
  · simp [hy]
  · rw [hsame y i (lt_of_le_of_ne (hw y) (Ne.symm hy))]

end RC156
