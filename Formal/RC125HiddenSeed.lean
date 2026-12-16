import Formal.RC110Submission

set_option autoImplicit false
open scoped BigOperators
namespace RC125

-- A complete trace has one scene-compatibility function, shared by every
-- compatible deterministic policy. Coefficients encode the hidden seed.
noncomputable def hidden {X Y I : Type*} [Fintype I]
    (w : I → ℝ) (Q : I → X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  ∑ i,w i*Q i x y

theorem factored_hidden {X Y I : Type*} [Fintype I]
    (w : I → ℝ) (Q : I → X → Y → ℝ) (a : I → Y → ℝ) (c : X → Y → ℝ)
    (h : ∀ i x y,Q i x y=a i y*c x y) (x : X) (y : Y) :
    hidden w Q x y=(∑ i,w i*a i y)*c x y := by
  unfold hidden
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [h]
  ring

-- Exact TV averaging for hidden seeds, not merely the convexity bound.
theorem hidden_mixture_tv {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    (p b d : X → ℝ) (w : I → ℝ) (Q : I → X → Y → ℝ)
    (a : I → Y → ℝ) (c : X → Y → ℝ)
    (hw : ∀ i,0≤w i) (ha : ∀ i y,0≤a i y)
    (h : ∀ i x y,Q i x y=a i y*c x y) :
    RC103.labelledTV p (hidden w Q) b d=∑ i,w i*RC103.labelledTV p (Q i) b d := by
  simp only [RC108TV.labelledTV_contrast]
  let L : Y → ℝ := fun y => RC108.contrast p (fun x => b x-d x) (fun x => c x y)
  have he (y : Y) : RC108.contrast p (fun x => b x-d x) (fun x => hidden w Q x y)=
      (∑ i,w i*a i y)*L y := by
    change (∑ x,p x*(b x-d x)*hidden w Q x y)=
      (∑ i,w i*a i y)*(∑ x,p x*(b x-d x)*c x y)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [factored_hidden w Q a c h]
    ring
  have ht (i : I) (y : Y) : RC108.contrast p (fun x => b x-d x) (fun x => Q i x y)=a i y*L y := by
    change (∑ x,p x*(b x-d x)*Q i x y)=
      a i y*(∑ x,p x*(b x-d x)*c x y)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [h i x y]
    ring
  have hp (y : Y) : 0≤∑ i,w i*a i y :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (ha i y))
  calc
    _ = ∑ y,(∑ i,w i*a i y)*|L y| := by
      apply Finset.sum_congr rfl
      intro y _
      rw [he,abs_mul,abs_of_nonneg (hp y)]
    _ = ∑ y,∑ i,w i*(a i y*|L y|) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i,∑ y,w i*(a i y*|L y|) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [ht,abs_mul,abs_of_nonneg (ha i y)]

-- Recovery coefficient when the trace has positive total seed weight.
-- A zero total coefficient is an impossible trace for all scenes.
noncomputable def seedWeight {Y I : Type*} [Fintype I] (w : I → ℝ) (a : I → Y → ℝ)
    (y : Y) (i : I) : ℝ :=
  if (∑ j,w j*a j y)=0 then w i else w i*a i y/(∑ j,w j*a j y)

theorem seedWeight_row {Y I : Type*} [Fintype I] (w : I → ℝ) (a : I → Y → ℝ)
    (hs : ∑ i,w i=1) (y : Y) : ∑ i,seedWeight w a y i=1 := by
  classical
  by_cases h : (∑ j,w j*a j y)=0
  · simp [seedWeight,h,hs]
  · simp only [seedWeight,if_neg h,← Finset.sum_div]
    exact div_self h

theorem seedWeight_nonnegative {Y I : Type*} [Fintype I] (w : I → ℝ) (a : I → Y → ℝ)
    (hw : ∀ i,0≤w i) (ha : ∀ i y,0≤a i y) (y : Y) (i : I) :
    0≤seedWeight w a y i := by
  unfold seedWeight
  split_ifs
  · exact hw i
  · exact div_nonneg (mul_nonneg (hw i) (ha i y))
      (Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (ha j y)))

theorem seed_recovery {X Y I : Type*} [Fintype I]
    (w : I → ℝ) (Q : I → X → Y → ℝ) (a : I → Y → ℝ) (c : X → Y → ℝ)
    (hw : ∀ i,0≤w i) (ha : ∀ i y,0≤a i y)
    (h : ∀ i x y,Q i x y=a i y*c x y) (x : X) (y : Y) (i : I) :
    hidden w Q x y*seedWeight w a y i=w i*Q i x y := by
  classical
  rw [factored_hidden w Q a c h,h]
  unfold seedWeight
  by_cases hz : (∑ j,w j*a j y)=0
  · have hi : w i*a i y≤∑ j,w j*a j y :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (ha j y)) (Finset.mem_univ i)
    rw [hz] at hi
    have hh := le_antisymm hi (mul_nonneg (hw i) (ha i y))
    rw [if_pos hz,hz]
    calc
      _ = 0 := by ring
      _ = w i*(a i y*c x y) := by rw [← mul_assoc,hh,zero_mul]
  · rw [if_neg hz]
    field_simp [hz] <;> ring

end RC125
