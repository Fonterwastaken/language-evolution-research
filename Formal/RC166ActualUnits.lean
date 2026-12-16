import Formal.RC163PhysicalRegret

set_option autoImplicit false
open scoped BigOperators
namespace RC166
open RC102 RC109 RC118Param

noncomputable def sceneMass (q r : ℝ) (x : ℕ) : ℝ :=
  q*(if x=0 then r else if x=3 then 2 else 1)
noncomputable def sceneScore (x : ℕ) : ℝ := (x:ℝ)/3
noncomputable def price (d : ℝ) (t : ℕ) : ℝ :=
  if t=1 then 1/6 else if t=3 then 1/2 else 2/3+d
noncomputable def positiveMargin (q r d : ℝ) (t x : ℕ) : ℝ :=
  sceneMass q r x*max (sceneScore x-price d t) 0
noncomputable def negativeMargin (q r d : ℝ) (t x : ℕ) : ℝ :=
  sceneMass q r x*max (price d t-sceneScore x) 0

theorem actual_prior (q : ℝ) (hq : 0<q) (hq' : q≤1/5) :
    let r := (1-4*q)/q
    (1≤r) ∧ (∀ x∈scenes,0<sceneMass q r x) ∧
    (scenes.map (sceneMass q r)).sum=1 := by
  dsimp
  have hr : 1≤(1-4*q)/q := (le_div_iff₀ hq).mpr (by linarith)
  have hrp : 0<(1-4*q)/q := lt_of_lt_of_le (by norm_num) hr
  refine ⟨hr,?_,?_⟩
  · intro x hx
    unfold sceneMass
    split_ifs <;> positivity
  · norm_num [scenes,sceneMass]
    field_simp [ne_of_gt hq] <;> ring

-- Check actual prices and signed margins, not an assumed scale relation.
theorem margins_unit (r d : ℝ) (t x : ℕ) (hd : 0≤d) (hd' : d≤1/6)
    (ht : t=1 ∨ t=3 ∨ t=5) (hx : x≤3) :
    positiveMargin 1 r d t x=pos d t x ∧
      negativeMargin 1 r d t x=neg r d t x := by
  constructor <;> rcases ht with h|h|h <;> subst t <;> interval_cases x <;>
    norm_num [positiveMargin,negativeMargin,sceneMass,sceneScore,price,pos,neg] <;>
    (try simp (disch := linarith) only [max_eq_left,max_eq_right]) <;> ring
  · exact Or.inr (by linarith)
  · linarith
  · exact hd
  · rw [max_eq_left (by linarith : 0 ≤ (1:ℝ)/3-d)]
    ring
  · exact Or.inl (by linarith)
  · exact max_eq_left (by linarith)
  · exact hd
  · linarith

theorem margins_scaled (q r d : ℝ) (t x : ℕ) (hd : 0≤d) (hd' : d≤1/6)
    (ht : t=1 ∨ t=3 ∨ t=5) (hx : x≤3) :
    positiveMargin q r d t x=q*pos d t x ∧
      negativeMargin q r d t x=q*neg r d t x := by
  obtain ⟨hp,hn⟩ := margins_unit r d t x hd hd' ht hx
  constructor
  · rw [← hp]
    unfold positiveMargin sceneMass
    ring
  · rw [← hn]
    unfold negativeMargin sceneMass
    ring

theorem terminal_bounded (t : QueryTree) (s c : List ℕ)
    (hs : ∀ x∈s,x≤3) (hc : c∈terminalCells t s) :
    ∀ x∈c,x≤3 := by
  induction t generalizing s c with
  | leaf =>
    simp [terminalCells] at hc
    subst c
    exact hs
  | split b l r ihl ihr =>
    simp only [terminalCells,List.mem_append] at hc
    rcases hc with h|h
    · exact ihl _ _ (fun x hx => hs x (List.mem_filter.mp hx).1) h
    · exact ihr _ _ (fun x hx => hs x (List.mem_filter.mp hx).1) h

theorem partition_bounded (t : QueryTree) (c : List ℕ) (hc : c∈partitionOf t) :
    ∀ x∈c,x≤3 := by
  unfold partitionOf canonicalCells at hc
  obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp hc
  apply terminal_bounded t scenes c
  · intro x hx
    simp [scenes] at hx
    rcases hx with h|h|h|h <;> omega
  · exact (List.mem_filter.mp hh).1

theorem list_map_scale {A : Type*} (s : List A) (f g : A → ℝ) (q : ℝ)
    (h : ∀ x∈s,g x=q*f x) : (s.map g).sum=q*(s.map f).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    rw [h a (by simp),ih (fun x hx => h x (by simp [hx]))]

noncomputable def actualCell (q r d : ℝ) (t : ℕ) (c : List ℕ) : ℝ :=
  min (c.map (positiveMargin q r d t)).sum (c.map (negativeMargin q r d t)).sum
noncomputable def actualReg (q r d : ℝ) (t : ℕ) (a : QueryTree) : ℝ :=
  ((partitionOf a).map (actualCell q r d t)).sum

theorem actual_reg_scaled (q r d : ℝ) (t : ℕ) (a : QueryTree)
    (hq : 0≤q) (hd : 0≤d) (hd' : d≤1/6) (ht : t=1 ∨ t=3 ∨ t=5) :
    actualReg q r d t a=q*realReg r d t a := by
  unfold actualReg realReg
  apply list_map_scale
  intro c hc
  unfold actualCell realCell
  have hp := list_map_scale c (pos d t) (positiveMargin q r d t) q
    (fun x hx => (margins_scaled q r d t x hd hd' ht (partition_bounded a c hc x hx)).1)
  have hn := list_map_scale c (neg r d t) (negativeMargin q r d t) q
    (fun x hx => (margins_scaled q r d t x hd hd' ht (partition_bounded a c hc x hx)).2)
  rw [hp,hn,RC163.min_scale _ _ _ hq]

noncomputable def labelA (x : ℕ) : ℝ := if x=3 then 1 else 0
noncomputable def labelB (x : ℕ) : ℝ := if x=1 ∨ x=2 then 1 else 0
noncomputable def actualContrast (q r : ℝ) (x : ℕ) : ℝ :=
  sceneMass q r x*(labelA x-labelB x)

theorem actual_contrast_scaled (q r : ℝ) (x : ℕ) (hx : x≤3) :
    actualContrast q r x=q*(hnum x:ℝ) := by
  interval_cases x <;> norm_num [actualContrast,sceneMass,labelA,labelB,hnum] <;> ring

theorem int_sum_cast {A : Type*} (s : List A) (f : A → ℤ) :
    ((s.map f).sum:ℝ)=(s.map (fun x => (f x:ℝ))).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih]

noncomputable def actualTV (q r : ℝ) (a : QueryTree) : ℝ :=
  ((partitionOf a).map (fun c => |(c.map (actualContrast q r)).sum|)).sum

theorem actual_tv_scaled (q r : ℝ) (a : QueryTree) (hq : 0≤q) :
    actualTV q r a=q*(tvNum a:ℝ) := by
  unfold actualTV tvNum
  rw [cast_map_sum]
  apply list_map_scale
  intro c hc
  have h := list_map_scale c (fun x => (hnum x:ℝ)) (actualContrast q r) q
    (fun x hx => actual_contrast_scaled q r x (partition_bounded a c hc x hx))
  rw [h,abs_mul,abs_of_nonneg hq,← int_sum_cast,Nat.cast_natAbs,Int.cast_abs]

noncomputable def actualCost (q r d w1 w2 w3 : ℝ) (P : RC122.Policy) : ℝ :=
  w1*actualReg q r d 1 P.1+w2*actualReg q r d 3 P.2.1+w3*actualReg q r d 5 P.2.2
noncomputable def actualInfo (q r w1 w2 w3 : ℝ) (P : RC122.Policy) : ℝ :=
  w1*actualTV q r P.1+w2*actualTV q r P.2.1+w3*actualTV q r P.2.2

theorem actual_cost_scaled (q r d w1 w2 w3 : ℝ) (P : RC122.Policy)
    (hq : 0≤q) (hd : 0≤d) (hd' : d≤1/6) :
    actualCost q r d w1 w2 w3 P=q*RC122.cost r d w1 w2 w3 P := by
  unfold actualCost RC122.cost weightedR
  rw [actual_reg_scaled q r d 1 _ hq hd hd' (by simp),
    actual_reg_scaled q r d 3 _ hq hd hd' (by simp),
    actual_reg_scaled q r d 5 _ hq hd hd' (by simp)]
  ring

theorem actual_info_scaled (q r w1 w2 w3 : ℝ) (P : RC122.Policy) (hq : 0≤q) :
    actualInfo q r w1 w2 w3 P=q*RC122.info w1 w2 w3 P := by
  unfold actualInfo RC122.info weightedV
  rw [actual_tv_scaled q r _ hq,actual_tv_scaled q r _ hq,actual_tv_scaled q r _ hq]
  ring

-- The feasible set is defined by the actual mass-weighted Bayes costs and
-- label contrasts, independently of the earlier normalized frontier.
def ActualFeasible (q r d w1 w2 w3 B V : ℝ) : Prop :=
  ∃ a b : Fin 16, ∃ n : ℕ, ∃ (P : Fin n → RC122.Policy) (w : Fin n → ℝ),
    (∀ i,0≤w i) ∧ (∑ i,w i=1) ∧
    (∀ i,RC150.usesOnly [a.val,b.val] (P i).1 ∧
      RC150.usesOnly [a.val,b.val] (P i).2.1 ∧
      RC150.usesOnly [a.val,b.val] (P i).2.2) ∧
    (∑ i,w i*actualCost q r d w1 w2 w3 (P i))≤B ∧
    (∑ i,w i*actualInfo q r w1 w2 w3 (P i))=V

theorem actual_feasible_iff (q r d w1 w2 w3 B V : ℝ)
    (hq : 0<q) (hd : 0≤d) (hd' : d≤1/6) :
    ActualFeasible q r d w1 w2 w3 B V ↔ RC163.PhysicalFeasible r d w1 w2 w3 B q V := by
  classical
  have hc (n : ℕ) (P : Fin n → RC122.Policy) (w : Fin n → ℝ) :
      (∑ i,w i*actualCost q r d w1 w2 w3 (P i))=
        q*(∑ i,w i*RC122.cost r d w1 w2 w3 (P i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [actual_cost_scaled q r d w1 w2 w3 (P i) (le_of_lt hq) hd hd']
    ring
  have hv (n : ℕ) (P : Fin n → RC122.Policy) (w : Fin n → ℝ) :
      (∑ i,w i*actualInfo q r w1 w2 w3 (P i))=
        q*(∑ i,w i*RC122.info w1 w2 w3 (P i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [actual_info_scaled q r w1 w2 w3 (P i) (le_of_lt hq)]
    ring
  constructor
  · rintro ⟨a,b,n,P,w,hw,hs,hP,hR,hV⟩
    rw [hc n P w] at hR
    rw [hv n P w] at hV
    refine ⟨_,⟨a,b,n,P,w,hw,hs,hP,?_,rfl⟩,hV.symm⟩
    apply (le_div_iff₀ hq).mpr
    simpa only [mul_comm] using hR
  · rintro ⟨v,⟨a,b,n,P,w,hw,hs,hP,hR,hV⟩,hEq⟩
    refine ⟨a,b,n,P,w,hw,hs,hP,?_,?_⟩
    · rw [hc n P w,mul_comm]
      exact (le_div_iff₀ hq).mp hR
    · rw [hv n P w,hV,← hEq]

theorem exact_actual_frontier (q d g w1 w2 w3 B : ℝ)
    (hq : 0<q) (hq' : q≤1/5) (hd : 0<d) (hd' : d≤1/6)
    (hg : 1/6≤g) (hge : g+d=min (1/3+2*d) (2/3-2*d))
    (hw1 : 0<w1) (hw2 : 0<w2) (hw3 : 0<w3)
    (hw13 : w3*d≤w1/6) (hw23 : w3*d≤w2/6) (hB : 0≤B) :
    IsLeast {V : ℝ | ActualFeasible q ((1-4*q)/q) d w1 w2 w3 B V}
      (q*RC122.frontier d g w1 w2 w3 (B/q)) := by
  have hr : 1≤(1-4*q)/q := (le_div_iff₀ hq).mpr (by linarith)
  have he : {V : ℝ | ActualFeasible q ((1-4*q)/q) d w1 w2 w3 B V}=
      {V : ℝ | RC163.PhysicalFeasible ((1-4*q)/q) d w1 w2 w3 B q V} := by
    ext V
    exact actual_feasible_iff q ((1-4*q)/q) d w1 w2 w3 B V hq (le_of_lt hd) hd'
  rw [he]
  exact RC163.physical_frontier ((1-4*q)/q) d g w1 w2 w3 B q hr hd hd' hg hge
    hw1 hw2 hw3 hw13 hw23 hB hq

end RC166
