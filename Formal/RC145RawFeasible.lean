import Formal.RC141RawCatalogue

set_option autoImplicit false
open scoped BigOperators
namespace RC145
open RC102 RC109 RC118Param RC141

-- A common raw inventory, with unused slots filled by constant masks.
-- Each component is still a nonredundant depth-two policy.
def RawFeasible (r d w1 w2 w3 B V : ℝ) : Prop :=
  ∃ a b : Fin 16, ∃ n : ℕ, ∃ (P : Fin n → RC122.Policy) (w : Fin n → ℝ),
    (∀ i,0 ≤ w i) ∧ (∑ i,w i=1) ∧
    (∀ i,RC122.legal [a.val,b.val] (P i)) ∧
    (∑ i,w i*RC122.cost r d w1 w2 w3 (P i)) ≤ B ∧
    (∑ i,w i*RC122.info w1 w2 w3 (P i))=V

-- The converse direction uses the existing finite catalogue. For each
-- canonical inventory, find one raw pair containing every canonical tree.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem reverse_inventory (inv : List ℕ) (hi : inv ∈ inventories) :
    ∃ a b : Fin 16, (trees 2 scenes inv).all
      (fun t => decide (t ∈ trees 2 scenes [a.val,b.val]))=true := by
  simp only [inventories,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst inv <;> decide

theorem raw_policy_covered (r d w1 w2 w3 : ℝ) (a b : Fin 16)
    (P : RC122.Policy) (hP : RC122.legal [a.val,b.val] P) :
    ∃ Q : RC122.Policy, RC122.legal (canonicalInventory a b) Q ∧
      RC122.cost r d w1 w2 w3 P=RC122.cost r d w1 w2 w3 Q ∧
      RC122.info w1 w2 w3 P=RC122.info w1 w2 w3 Q := by
  obtain ⟨_,u,hu,eu⟩ := raw_partition_covered a b P.1 hP.1
  obtain ⟨_,v,hv,ev⟩ := raw_partition_covered a b P.2.1 hP.2.1
  obtain ⟨_,z,hz,ez⟩ := raw_partition_covered a b P.2.2 hP.2.2
  refine ⟨(u,v,z),⟨mem_legal_tree _ _ _ _ hu,mem_legal_tree _ _ _ _ hv,
      mem_legal_tree _ _ _ _ hz⟩,?_,?_⟩
  · simp only [RC122.cost,weightedR,realReg,eu,ev,ez]
  · simp only [RC122.info,weightedV,tvNum,eu,ev,ez]

-- The feasible set is invariant under canonicalization, not just its optimum.
theorem raw_feasible_iff (r d w1 w2 w3 B V : ℝ) :
    RawFeasible r d w1 w2 w3 B V ↔ RC122.Feasible r d w1 w2 w3 B V := by
  classical
  constructor
  · rintro ⟨a,b,n,P,w,hw,hs,hP,hR,hV⟩
    have H := fun i : Fin n => raw_policy_covered r d w1 w2 w3 a b (P i) (hP i)
    choose Q hQ hcost hinfo using H
    have hc : canonicalInventory a b ∈ inventories := by
      have hh := raw_pairs_check a b
      simp only [rawCheck,Bool.and_eq_true] at hh
      exact of_decide_eq_true hh.1
    refine ⟨canonicalInventory a b,hc,n,Q,w,hw,hs,hQ,?_,?_⟩
    · simpa only [hcost] using hR
    · simpa only [hinfo] using hV
  · rintro ⟨inv,hi,n,P,w,hw,hs,hP,hR,hV⟩
    obtain ⟨a,b,hab⟩ := reverse_inventory inv hi
    have hm (t : QueryTree) (ht : legalTree 2 scenes inv t) :
        legalTree 2 scenes [a.val,b.val] t := by
      apply mem_legal_tree
      exact of_decide_eq_true (all_true_of_mem (trees 2 scenes inv) _ t
        (legal_tree_mem _ _ _ _ ht) hab)
    refine ⟨a,b,n,P,w,hw,hs,?_,hR,hV⟩
    intro i
    exact ⟨hm _ (hP i).1,hm _ (hP i).2.1,hm _ (hP i).2.2⟩

theorem exact_raw_frontier (r d g w1 w2 w3 B : ℝ)
    (hr : 1 ≤ r) (hd : 0 < d) (hd' : d ≤ 1/6) (hg : 1/6 ≤ g)
    (hge : g+d=min (1/3+2*d) (2/3-2*d))
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hw13 : w3*d ≤ w1/6) (hw23 : w3*d ≤ w2/6) (hB : 0 ≤ B) :
    IsLeast {V : ℝ | RawFeasible r d w1 w2 w3 B V} (RC122.frontier d g w1 w2 w3 B) := by
  have he : {V : ℝ | RawFeasible r d w1 w2 w3 B V} =
      {V : ℝ | RC122.Feasible r d w1 w2 w3 B V} := by
    ext V
    exact raw_feasible_iff r d w1 w2 w3 B V
  rw [he]
  exact RC122.exact_full_frontier r d g w1 w2 w3 B hr hd hd' hg hge hw1 hw2 hw3 hw13 hw23 hB

end RC145
