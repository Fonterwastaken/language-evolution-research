import Formal.RC115Quantifier

set_option autoImplicit false
open scoped BigOperators
namespace RC118Param
open RC102 RC109

-- Normalize by q: scene masses become (r,1,1,2), r≥1.
-- The score gaps are 1/3 and the third price is 2/3+d, 0<d ≤ 1/6.
noncomputable def pos (d : ℝ) (t x : ℕ) : ℝ :=
  if t=1 then
    match x with
    | 1 => 1/6
    | 2 => 1/2
    | 3 => 5/3
    | _ => 0
  else if t=3 then
    match x with
    | 2 => 1/6
    | 3 => 1
    | _ => 0
  else if x=3 then 2/3-2*d else 0

noncomputable def neg (r d : ℝ) (t x : ℕ) : ℝ :=
  if t=1 then (if x=0 then r/6 else 0)
  else if t=3 then (if x=0 then r/2 else if x=1 then 1/6 else 0)
  else if x=0 then r*(2/3+d) else if x=1 then 1/3+d else if x=2 then d else 0

noncomputable def scale (d : ℝ) (t : ℕ) : ℝ := if t=5 then d else 1/6

noncomputable def realCell (r d : ℝ) (t : ℕ) (s : List ℕ) : ℝ :=
  min (s.map (pos d t)).sum (s.map (neg r d t)).sum

noncomputable def realReg (r d : ℝ) (t : ℕ) (a : QueryTree) : ℝ :=
  ((partitionOf a).map (realCell r d t)).sum

theorem margin_lower (r d : ℝ) (t x : ℕ) (hr : 1≤r) (hd : 0 ≤ d)
    (hd' : d≤1/6) (ht : t=1 ∨ t=3 ∨ t=5) (hx : x≤3) :
    scale d t*((wt x*(2*x-t):ℕ):ℝ)≤pos d t x ∧
    scale d t*((wt x*(t-2*x):ℕ):ℝ)≤neg r d t x := by
  have hm := mul_nonneg (sub_nonneg.mpr hr) (show 0≤2/3+d by linarith)
  constructor <;> rcases ht with h|h|h <;> subst t <;> interval_cases x <;>
    norm_num [scale, pos, neg, wt] <;> nlinarith [hm]

theorem cast_map_sum {A : Type*} (s : List A) (f : A → ℕ) :
    ((s.map f).sum:ℝ)=(s.map (fun x => (f x:ℝ))).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih]

theorem list_scale_le {A : Type*} (s : List A) (f g : A → ℝ) (c : ℝ)
    (h : ∀ x ∈ s,c*f x≤g x) : c*(s.map f).sum≤(s.map g).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem realCell_lower (r d : ℝ) (t : ℕ) (s : List ℕ) (hr : 1≤r) (hd : 0≤d)
    (hd' : d≤1/6) (ht : t=1 ∨ t=3 ∨ t=5) (hs : ∀ x∈s,x≤3) :
    scale d t*(cellReg t s:ℝ)≤realCell r d t s := by
  have hc : 0≤scale d t := by unfold scale; split_ifs <;> linarith
  have ha := list_scale_le s (fun x => ((wt x*(2*x-t):ℕ):ℝ)) (pos d t) (scale d t)
    (fun x hx => (margin_lower r d t x hr hd hd' ht (hs x hx)).1)
  have hb := list_scale_le s (fun x => ((wt x*(t-2*x):ℕ):ℝ)) (neg r d t) (scale d t)
    (fun x hx => (margin_lower r d t x hr hd hd' ht (hs x hx)).2)
  rw [← cast_map_sum] at ha hb
  unfold cellReg realCell
  rw [Nat.cast_min]
  apply le_min
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hc) ha
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc) hb

def validCells (a : QueryTree) : Bool :=
  (partitionOf a).all (fun c => c.all (fun x => decide (x≤3)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_inventory (inv : List ℕ) (hi : inv∈inventories) :
    (trees 2 scenes inv).all validCells=true := by
  simp only [inventories,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst inv <;> decide

theorem legal_cell_bound (inv : List ℕ) (a : QueryTree) (hi : inv∈inventories)
    (ha : legalTree 2 scenes inv a) :
    ∀ c ∈ partitionOf a, ∀ x ∈ c, x ≤ 3 := by
  have h := all_true_of_mem (trees 2 scenes inv) validCells a (legal_tree_mem _ _ _ _ ha) (valid_inventory inv hi)
  unfold validCells at h
  intro c hc x hx
  have hh := all_true_of_mem (partitionOf a) _ c hc h
  exact of_decide_eq_true (all_true_of_mem c _ x hx hh)

theorem realReg_lower (r d : ℝ) (t : ℕ) (inv : List ℕ) (a : QueryTree)
    (hi : inv∈inventories) (ha : legalTree 2 scenes inv a)
    (hr : 1≤r) (hd : 0≤d) (hd' : d≤1/6) (ht : t=1 ∨ t=3 ∨ t=5) :
    scale d t*(regNum t a:ℝ)≤realReg r d t a := by
  have h := list_scale_le (partitionOf a) (fun s => (cellReg t s:ℝ))
    (realCell r d t) (scale d t)
    (fun s hs => realCell_lower r d t s hr hd hd' ht (legal_cell_bound inv a hi ha s hs))
  rw [← cast_map_sum] at h
  exact h

def priceCheck (inv : List ℕ) (a : QueryTree) : Bool :=
  decide (2≤tvNum a+2*regNum 3 a ∧ 4≤tvNum a+2*regNum 5 a ∧
    (injectiveInventory inv=true → 2≤tvNum a+2*regNum 1 a))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem per_price_inventory (inv : List ℕ) (hi : inv∈inventories) :
    (trees 2 scenes inv).all (priceCheck inv)=true := by
  simp only [inventories,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst inv <;> decide

theorem per_price_bounds (inv : List ℕ) (a : QueryTree)
    (hi : inv∈inventories) (ha : legalTree 2 scenes inv a) :
    2≤tvNum a+2*regNum 3 a ∧ 4≤tvNum a+2*regNum 5 a ∧
    (injectiveInventory inv=true → 2≤tvNum a+2*regNum 1 a) :=
  of_decide_eq_true (all_true_of_mem (trees 2 scenes inv) _ a
    (legal_tree_mem _ _ _ _ ha) (per_price_inventory inv hi))

theorem affine_bound (r d : ℝ) (t k : ℕ) (inv : List ℕ) (a : QueryTree)
    (hi : inv∈inventories) (ha : legalTree 2 scenes inv a) (hr : 1≤r)
    (hd : 0≤d) (hd' : d≤1/6) (ht : t=1 ∨ t=3 ∨ t=5)
    (hk : k≤tvNum a+2*regNum t a) :
    d*(k:ℝ)≤d*(tvNum a:ℝ)+2*realReg r d t a := by
  have h := realReg_lower r d t inv a hi ha hr hd hd' ht
  have hs : d≤scale d t := by unfold scale; split_ifs <;> linarith
  have hR := le_trans (mul_le_mul_of_nonneg_right hs (by positivity : 0≤(regNum t a:ℝ))) h
  have hK : (k:ℝ)≤(tvNum a:ℝ)+2*(regNum t a:ℝ) := by exact_mod_cast hk
  have hmul := mul_le_mul_of_nonneg_left hK hd
  nlinarith only [hR,hmul]

noncomputable def weightedR (r d w1 w2 w3 : ℝ) (a b c : QueryTree) : ℝ :=
  w1*realReg r d 1 a+w2*realReg r d 3 b+w3*realReg r d 5 c
noncomputable def weightedV (w1 w2 w3 : ℝ) (a b c : QueryTree) : ℝ :=
  w1*tvNum a+w2*tvNum b+w3*tvNum c

-- These are the exact affine supporting inequalities for the entire parameter family.
theorem family_affine_bounds (r d w1 w2 w3 : ℝ) (inv : List ℕ) (a b c : QueryTree)
    (hi : inv∈inventories) (ha : legalTree 2 scenes inv a) (hb : legalTree 2 scenes inv b)
    (hc : legalTree 2 scenes inv c) (hr : 1≤r) (hd : 0≤d) (hd' : d≤1/6)
    (hw1 : 0≤w1) (hw2 : 0≤w2) (hw3 : 0≤w3) :
    2*d*(w2+2*w3)≤d*weightedV w1 w2 w3 a b c+2*weightedR r d w1 w2 w3 a b c ∧
    (injectiveInventory inv=true →
      2*d*(w1+w2+2*w3)≤d*weightedV w1 w2 w3 a b c+2*weightedR r d w1 w2 w3 a b c) := by
  have h1 := affine_bound r d 1 0 inv a hi ha hr hd hd' (by simp) (Nat.zero_le _)
  have h2 := affine_bound r d 3 2 inv b hi hb hr hd hd' (by simp) (per_price_bounds inv b hi hb).1
  have h3 := affine_bound r d 5 4 inv c hi hc hr hd hd' (by simp) (per_price_bounds inv c hi hc).2.1
  have H2 := mul_le_mul_of_nonneg_left h2 hw2
  have H3 := mul_le_mul_of_nonneg_left h3 hw3
  constructor
  · have H1 := mul_le_mul_of_nonneg_left h1 hw1
    unfold weightedV weightedR
    norm_num at H1 H2 H3
    nlinarith only [H1,H2,H3]
  · intro hinj
    have h1' := affine_bound r d 1 2 inv a hi ha hr hd hd' (by simp) ((per_price_bounds inv a hi ha).2.2 hinj)
    have H1 := mul_le_mul_of_nonneg_left h1' hw1
    unfold weightedV weightedR
    norm_num at H1 H2 H3
    nlinarith only [H1,H2,H3]

theorem family_entry_cost (r d w1 w2 w3 : ℝ) (inv : List ℕ) (a b c : QueryTree)
    (hi : inv∈inventories) (ha : legalTree 2 scenes inv a) (hb : legalTree 2 scenes inv b)
    (hc : legalTree 2 scenes inv c) (hr : 1≤r) (hd : 0≤d) (hd' : d≤1/6)
    (hw1 : 0≤w1) (hw2 : 0≤w2) (hw3 : 0≤w3)
    (hw13 : w3*d≤w1/6) (hw23 : w3*d≤w2/6)
    (hnon : injectiveInventory inv=false) :
    w3*d≤weightedR r d w1 w2 w3 a b c := by
  have h1 := realReg_lower r d 1 inv a hi ha hr hd hd' (by simp)
  have h2 := realReg_lower r d 3 inv b hi hb hr hd hd' (by simp)
  have h3 := realReg_lower r d 5 inv c hi hc hr hd hd' (by simp)
  norm_num [scale] at h1 h2 h3
  have H1 := mul_le_mul_of_nonneg_left h1 hw1
  have H2 := mul_le_mul_of_nonneg_left h2 hw2
  have H3 := mul_le_mul_of_nonneg_left h3 hw3
  have h := (weighted_tree_bounds inv a b c hi ha hb hc).2.2 hnon
  unfold totalReg at h
  have hsum : (1:ℝ)≤(regNum 1 a:ℝ)+(regNum 3 b:ℝ)+(regNum 5 c:ℝ) := by exact_mod_cast h
  have p1 := mul_nonneg (sub_nonneg.mpr hw13) (show 0≤(regNum 1 a:ℝ) by positivity)
  have p2 := mul_nonneg (sub_nonneg.mpr hw23) (show 0≤(regNum 3 b:ℝ) by positivity)
  have p3 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hw3 hd)
  unfold weightedR
  nlinarith only [H1,H2,H3,p1,p2,p3]

end RC118Param
