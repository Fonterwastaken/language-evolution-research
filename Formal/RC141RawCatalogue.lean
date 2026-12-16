import Formal.RC122FullFrontier

set_option autoImplicit false
namespace RC141
open RC102 RC109

-- All four-scene Boolean predicates, with complement identified by requiring
-- the value at scene 0 to be zero. Constants are discarded.
def canonicalMask (b : Fin 16) : ℕ :=
  if b.val % 2=0 then b.val else 15-b.val

def canonicalInventory (a b : Fin 16) : List ℕ :=
  [2,4,6,8,10,12,14].filter (fun x => x==canonicalMask a || x==canonicalMask b)

def rawCheck (a b : Fin 16) : Bool :=
  decide (canonicalInventory a b∈inventories) &&
    (trees 2 scenes [a.val,b.val]).all (fun t =>
      (trees 2 scenes (canonicalInventory a b)).any (fun u =>
        decide (partitionOf t=partitionOf u)))

-- All 256 raw pairs, including both constants, duplicate predicates and
-- either complement orientation. Kernel reduction only, no native_decide.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem raw_pairs_check : ∀ a b : Fin 16, rawCheck a b=true := by decide

theorem raw_partition_covered (a b : Fin 16) (t : QueryTree)
    (ht : legalTree 2 scenes [a.val,b.val] t) :
    canonicalInventory a b∈inventories ∧
      ∃ u, u∈trees 2 scenes (canonicalInventory a b) ∧ partitionOf t=partitionOf u := by
  have h := raw_pairs_check a b
  simp only [rawCheck,Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1,?_⟩
  have hh := all_true_of_mem (trees 2 scenes [a.val,b.val]) _ t
    (legal_tree_mem _ _ _ _ ht) h.2
  obtain ⟨u,hu,he⟩ := List.any_eq_true.mp hh
  exact ⟨u,hu,of_decide_eq_true he⟩

end RC141
