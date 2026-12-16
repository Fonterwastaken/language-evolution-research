import Formal.Coupling
import Formal.FourScene

set_option autoImplicit false
namespace RC105
open RC102

abbrev Parts := List (List (List ℕ))
def lowPartsFor (inv : List ℕ) : List Parts :=
  let ts := trees 2 scenes inv
  ts.flatMap (fun a => ts.flatMap (fun b => ts.flatMap (fun c =>
    if (policyStats a b c).regret = 0 ∧ (policyStats a b c).paid = 4 then
      [[partitionOf a,partitionOf b,partitionOf c]] else [])))

def catalogue : List Parts := [
  [[[0],[1,2],[3]],[[0,1],[2,3]],[[0],[1,2],[3]]],
  PB, PA,
  [[[0],[1],[2,3]],[[0,1],[2,3]],[[0,1],[2],[3]]],
  [[[0],[1,3],[2]],[[0,1],[2,3]],[[0,1],[2],[3]]],
  [[[0],[1,3],[2]],[[0,1],[2,3]],[[0,2],[1],[3]]],
  [[[0],[1],[2,3]],[[0,1],[2,3]],[[0,2],[1],[3]]]]

-- The eighth inventory/partition combination shares the fourth partition triple.
-- We retain each distinct transcript partition triple only once.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_catalogue_check (inv : List ℕ) (hi : inv ∈ inventories) :
    (lowPartsFor inv).all (fun p => decide (p ∈ catalogue)) = true := by
  simp only [inventories, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst inv <;> decide

theorem optimal_parts_mem (g : ℝ) (hg : 0 < g) (hh : g < 1/24)
    (inv : List ℕ) (a b c : QueryTree)
    (ha : legalTree 2 scenes inv a) (hb : legalTree 2 scenes inv b) (hc : legalTree 2 scenes inv c)
    (hopt : finiteOptimal g inv (policyStats a b c)) :
    [partitionOf a,partitionOf b,partitionOf c] ∈ catalogue := by
  have hi := hopt.1.1
  have hphase := low_all_optima g hg hh inv (policyStats a b c) hopt
  have hm : [partitionOf a,partitionOf b,partitionOf c] ∈ lowPartsFor inv := by
    unfold lowPartsFor
    apply List.mem_flatMap.mpr
    refine ⟨a,legal_tree_mem _ _ _ _ ha,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨b,legal_tree_mem _ _ _ _ hb,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨c,legal_tree_mem _ _ _ _ hc,?_⟩
    simp [hphase.1,hphase.2.1]
  exact of_decide_eq_true (all_true_of_mem (lowPartsFor inv) (fun p => decide (p ∈ catalogue)) _ hm (low_catalogue_check inv hi))

def balancedLabels : List (List ℕ) := [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
def labelSig (p : Parts) (b : List ℕ) : ℕ × ℕ × ℕ :=
  (posteriorMass p b 0 1,posteriorMass p b 1 2,posteriorMass p b 1 1)
def counts (p : Parts) (b d : List ℕ) : Counts :=
  p.flatMap (fun partition => partition.flatMap (fun cell =>
    [false,true].map (fun truth => (countLabel cell b truth,countLabel cell d truth))))
-- Use integer arithmetic for the kernel reduction. Rational normalization is
-- independently proved below, rather than relying on opaque Rat decidability.
def mapNum (rows : Counts) : ℕ := (rows.map (fun p => max p.1 p.2)).sum
def retRow (p : ℕ × ℕ) : ℕ := (12/(p.1+p.2))*(p.1^2+p.2^2)
def retNum (rows : Counts) : ℕ := (rows.map retRow).sum

theorem map_num_eq (rows : Counts) : mapSuccess rows = (mapNum rows : ℚ)/24 := by
  induction rows with
  | nil => simp [mapSuccess,mapNum]
  | cons p ps ih =>
    simp only [mapSuccess,mapNum,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    rw [ih]
    have hmax : max (p.1:ℚ) (p.2:ℚ) = ((max p.1 p.2 : ℕ) : ℚ) := by
      rcases le_total p.1 p.2 with h | h
      · have hh : (p.1:ℚ) ≤ (p.2:ℚ) := by exact_mod_cast h
        rw [max_eq_right hh,max_eq_right h]
      · have hh : (p.2:ℚ) ≤ (p.1:ℚ) := by exact_mod_cast h
        rw [max_eq_left hh,max_eq_left h]
    rw [hmax]
    ring

theorem ret_row_eq (u v : ℕ) (hu : u ≤ 2) (hv : v ≤ 2) :
    (if u+v=0 then (0:ℚ) else ((u:ℚ)^2+(v:ℚ)^2)/(24*(u+v:ℚ))) = (retRow (u,v):ℚ)/288 := by
  interval_cases u <;> interval_cases v <;> norm_num [retRow]

theorem ret_num_eq (rows : Counts) (h : ∀ p ∈ rows, p.1 ≤ 2 ∧ p.2 ≤ 2) :
    returnSuccess rows = (retNum rows : ℚ)/288 := by
  induction rows with
  | nil => simp [returnSuccess,retNum]
  | cons p ps ih =>
    have hp := h p (by simp)
    have hs : ∀ q ∈ ps, q.1 ≤ 2 ∧ q.2 ≤ 2 := fun q hq => h q (by simp [hq])
    have he := ih hs
    simp only [returnSuccess,retNum,List.map_cons,List.sum_cons,Nat.cast_add] at he ⊢
    rw [he,ret_row_eq p.1 p.2 hp.1 hp.2]
    ring

def smallRows (p : Parts) (b d : List ℕ) : Bool :=
  (counts p b d).all (fun u => decide (u.1 ≤ 2 ∧ u.2 ≤ 2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_rows_small : catalogue.all (fun p => balancedLabels.all (fun b =>
    balancedLabels.all (fun d => smallRows p b d))) = true := by decide

theorem catalogue_rows_small (p : Parts) (b d : List ℕ)
    (hp : p ∈ catalogue) (hb : b ∈ balancedLabels) (hd : d ∈ balancedLabels) :
    ∀ u ∈ counts p b d, u.1 ≤ 2 ∧ u.2 ≤ 2 := by
  have h1 := all_true_of_mem catalogue _ p hp all_rows_small
  have h2 := all_true_of_mem balancedLabels _ b hb h1
  have h3 := all_true_of_mem balancedLabels _ d hd h2
  intro u hu
  exact of_decide_eq_true (all_true_of_mem (counts p b d) (fun v => decide (v.1 ≤ 2 ∧ v.2 ≤ 2)) u hu h3)

def matchedBound (p q : Parts) (b d : List ℕ) : Bool :=
  if labelSig p b = labelSig q b ∧ labelSig p d = labelSig q d then
    let m := mapNum (counts p b d)
    let n := mapNum (counts q b d)
    let r := retNum (counts p b d)
    let s := retNum (counts q b d)
    decide (m ≤ n+2 ∧ n ≤ m+2 ∧ r ≤ s+24 ∧ s ≤ r+24 ∧ 12*m+s=12*n+r)
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_matched_bounds : catalogue.all (fun p => catalogue.all (fun q =>
    balancedLabels.all (fun b => balancedLabels.all (fun d => matchedBound p q b d)))) = true := by decide

theorem catalogue_sharp_bound (p q : Parts) (b d : List ℕ)
    (hp : p ∈ catalogue) (hq : q ∈ catalogue) (hb : b ∈ balancedLabels) (hd : d ∈ balancedLabels)
    (hm : labelSig p b = labelSig q b ∧ labelSig p d = labelSig q d) :
    |mapSuccess (counts p b d)-mapSuccess (counts q b d)| ≤ (1/12 : ℚ) ∧
    |returnSuccess (counts p b d)-returnSuccess (counts q b d)| ≤ (1/12 : ℚ) ∧
    mapSuccess (counts p b d)-mapSuccess (counts q b d) = returnSuccess (counts p b d)-returnSuccess (counts q b d) := by
  have h1 := all_true_of_mem catalogue _ p hp all_matched_bounds
  have h2 := all_true_of_mem catalogue _ q hq h1
  have h3 := all_true_of_mem balancedLabels _ b hb h2
  have h4 := all_true_of_mem balancedLabels _ d hd h3
  unfold matchedBound at h4
  rw [if_pos hm] at h4
  let m := mapNum (counts p b d)
  let n := mapNum (counts q b d)
  let r := retNum (counts p b d)
  let s := retNum (counts q b d)
  have he : m ≤ n+2 ∧ n ≤ m+2 ∧ r ≤ s+24 ∧ s ≤ r+24 ∧ 12*m+s=12*n+r := of_decide_eq_true h4
  have ha : (m:ℚ) ≤ (n:ℚ)+2 := by exact_mod_cast he.1
  have hb' : (n:ℚ) ≤ (m:ℚ)+2 := by exact_mod_cast he.2.1
  have hc : (r:ℚ) ≤ (s:ℚ)+24 := by exact_mod_cast he.2.2.1
  have hd' : (s:ℚ) ≤ (r:ℚ)+24 := by exact_mod_cast he.2.2.2.1
  have hf : 12*(m:ℚ)+(s:ℚ)=12*(n:ℚ)+(r:ℚ) := by exact_mod_cast he.2.2.2.2
  rw [map_num_eq, map_num_eq, ret_num_eq _ (catalogue_rows_small p b d hp hb hd), ret_num_eq _ (catalogue_rows_small q b d hq hb hd)]
  change |(m:ℚ)/24-(n:ℚ)/24| ≤ 1/12 ∧ |(r:ℚ)/288-(s:ℚ)/288| ≤ 1/12 ∧
    (m:ℚ)/24-(n:ℚ)/24=(r:ℚ)/288-(s:ℚ)/288
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩ <;> linarith

theorem bound_attainment : PA ∈ catalogue ∧ PB ∈ catalogue ∧
    [1,2] ∈ balancedLabels ∧ [1,3] ∈ balancedLabels ∧
    labelSig PA [1,2] = labelSig PB [1,2] ∧ labelSig PA [1,3] = labelSig PB [1,3] ∧
    mapSuccess (counts PB [1,2] [1,3])-mapSuccess (counts PA [1,2] [1,3]) = (1/12 : ℚ) ∧
    returnSuccess (counts PB [1,2] [1,3])-returnSuccess (counts PA [1,2] [1,3]) = (1/12 : ℚ) := by
  have h : PA ∈ catalogue ∧ PB ∈ catalogue ∧ [1,2] ∈ balancedLabels ∧ [1,3] ∈ balancedLabels ∧
      labelSig PA [1,2] = labelSig PB [1,2] ∧ labelSig PA [1,3] = labelSig PB [1,3] := by decide
  have ea : counts PA [1,2] [1,3] = RC102.a := by decide
  have eb : counts PB [1,2] [1,3] = RC102.b := by decide
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  obtain ⟨hm,hr,hm',hr',_,_⟩ := semantic_values
  exact ⟨ha,hb,hc,hd,he,hf,by rw [ea,eb,hm,hm']; norm_num,by rw [ea,eb,hr,hr']; norm_num⟩

end RC105
