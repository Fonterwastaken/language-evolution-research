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
  exact of_decide_eq_true (all_true_of_mem _ _ _ hm (low_catalogue_check inv hi))

def balancedLabels : List (List ℕ) := [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
def labelSig (p : Parts) (b : List ℕ) : ℕ × ℕ × ℕ :=
  (posteriorMass p b 0 1,posteriorMass p b 1 2,posteriorMass p b 1 1)
def counts (p : Parts) (b d : List ℕ) : Counts :=
  p.flatMap (fun partition => partition.flatMap (fun cell =>
    [false,true].map (fun truth => (countLabel cell b truth,countLabel cell d truth))))
def matchedBound (p q : Parts) (b d : List ℕ) : Bool :=
  if labelSig p b = labelSig q b ∧ labelSig p d = labelSig q d then
    decide (|mapSuccess (counts p b d)-mapSuccess (counts q b d)| ≤ (1/12 : ℚ) ∧
      |returnSuccess (counts p b d)-returnSuccess (counts q b d)| ≤ (1/12 : ℚ) ∧
      mapSuccess (counts p b d)-mapSuccess (counts q b d) =
        returnSuccess (counts p b d)-returnSuccess (counts q b d))
  else true

-- Small independent exhaustive check over the seven distinct optimal partition triples.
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
  have h1 := all_true_of_mem _ _ _ hp all_matched_bounds
  have h2 := all_true_of_mem _ _ _ hq h1
  have h3 := all_true_of_mem _ _ _ hb h2
  have h4 := all_true_of_mem _ _ _ hd h3
  unfold matchedBound at h4
  rw [if_pos hm] at h4
  exact of_decide_eq_true h4

theorem bound_attainment : PA ∈ catalogue ∧ PB ∈ catalogue ∧
    [1,2] ∈ balancedLabels ∧ [1,3] ∈ balancedLabels ∧
    labelSig PA [1,2] = labelSig PB [1,2] ∧ labelSig PA [1,3] = labelSig PB [1,3] ∧
    mapSuccess (counts PB [1,2] [1,3])-mapSuccess (counts PA [1,2] [1,3]) = (1/12 : ℚ) ∧
    returnSuccess (counts PB [1,2] [1,3])-returnSuccess (counts PA [1,2] [1,3]) = (1/12 : ℚ) := by decide

end RC105
