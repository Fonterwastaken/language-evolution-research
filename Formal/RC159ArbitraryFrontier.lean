import Formal.RC150DirectNormalization

set_option autoImplicit false
open scoped BigOperators
namespace RC159
open RC102 RC109 RC118Param

theorem usesOnly_mono (inv inv' : List ℕ) (t : QueryTree)
    (hsub : ∀ a∈inv,a∈inv') (h : RC150.usesOnly inv t) :
    RC150.usesOnly inv' t := by
  induction t with
  | leaf => trivial
  | split a l r ihl ihr =>
    exact ⟨hsub a h.1,ihl h.2.1,ihr h.2.2⟩

theorem legal_usesOnly (n : ℕ) (s inv : List ℕ) (t : QueryTree)
    (h : legalTree n s inv t) : RC150.usesOnly inv t := by
  induction t generalizing n s inv with
  | leaf => trivial
  | split a l r ihl ihr =>
    cases n with
    | zero => simp [legalTree] at h
    | succ n =>
      change a∈inv ∧ leftCell s a≠[] ∧ rightCell s a≠[] ∧
        legalTree n (leftCell s a) (removeBit inv a) l ∧
        legalTree n (rightCell s a) (removeBit inv a) r at h
      have hsub : ∀ j∈removeBit inv a,j∈inv := by
        intro j hj
        exact (List.mem_filter.mp hj).1
      exact ⟨h.1,usesOnly_mono _ _ _ hsub (ihl _ _ _ h.2.2.2.1),
        usesOnly_mono _ _ _ hsub (ihr _ _ _ h.2.2.2.2)⟩

-- Unrestricted finite trees; no assumptions of depth two, nonempty branches,
-- or absence of repeated queries in the definition of the feasible set.
def ArbitraryFeasible (r d w1 w2 w3 B V : ℝ) : Prop :=
  ∃ a b : Fin 16, ∃ n : ℕ, ∃ (P : Fin n → RC122.Policy) (w : Fin n → ℝ),
    (∀ i,0≤w i) ∧ (∑ i,w i=1) ∧
    (∀ i,RC150.usesOnly [a.val,b.val] (P i).1 ∧
      RC150.usesOnly [a.val,b.val] (P i).2.1 ∧
      RC150.usesOnly [a.val,b.val] (P i).2.2) ∧
    (∑ i,w i*RC122.cost r d w1 w2 w3 (P i))≤B ∧
    (∑ i,w i*RC122.info w1 w2 w3 (P i))=V

theorem arbitrary_policy_covered (r d w1 w2 w3 : ℝ) (a b : Fin 16)
    (P : RC122.Policy)
    (h : RC150.usesOnly [a.val,b.val] P.1 ∧
      RC150.usesOnly [a.val,b.val] P.2.1 ∧
      RC150.usesOnly [a.val,b.val] P.2.2) :
    ∃ Q : RC122.Policy, RC122.legal (RC141.canonicalInventory a b) Q ∧
      RC122.cost r d w1 w2 w3 P=RC122.cost r d w1 w2 w3 Q ∧
      RC122.info w1 w2 w3 P=RC122.info w1 w2 w3 Q := by
  obtain ⟨u,hu,eu⟩ := RC150.two_mask_normalization a b P.1 h.1
  obtain ⟨v,hv,ev⟩ := RC150.two_mask_normalization a b P.2.1 h.2.1
  obtain ⟨z,hz,ez⟩ := RC150.two_mask_normalization a b P.2.2 h.2.2
  refine ⟨(u,v,z),⟨hu,hv,hz⟩,?_,?_⟩
  · simp only [RC122.cost,weightedR,realReg,eu,ev,ez]
  · simp only [RC122.info,weightedV,tvNum,eu,ev,ez]

theorem arbitrary_feasible_iff (r d w1 w2 w3 B V : ℝ) :
    ArbitraryFeasible r d w1 w2 w3 B V ↔ RC122.Feasible r d w1 w2 w3 B V := by
  classical
  constructor
  · rintro ⟨a,b,n,P,w,hw,hs,hP,hR,hV⟩
    have H := fun i : Fin n => arbitrary_policy_covered r d w1 w2 w3 a b (P i) (hP i)
    choose Q hQ hcost hinfo using H
    have hc : RC141.canonicalInventory a b ∈ inventories := by
      have hh := RC141.raw_pairs_check a b
      simp only [RC141.rawCheck,Bool.and_eq_true] at hh
      exact of_decide_eq_true hh.1
    refine ⟨RC141.canonicalInventory a b,hc,n,Q,w,hw,hs,hQ,?_,?_⟩
    · simpa only [hcost] using hR
    · simpa only [hinfo] using hV
  · intro h
    obtain ⟨a,b,n,P,w,hw,hs,hP,hR,hV⟩ :=
      (RC145.raw_feasible_iff r d w1 w2 w3 B V).mpr h
    refine ⟨a,b,n,P,w,hw,hs,?_,hR,hV⟩
    intro i
    exact ⟨legal_usesOnly _ _ _ _ (hP i).1,
      legal_usesOnly _ _ _ _ (hP i).2.1,legal_usesOnly _ _ _ _ (hP i).2.2⟩

theorem exact_arbitrary_frontier (r d g w1 w2 w3 B : ℝ)
    (hr : 1≤r) (hd : 0<d) (hd' : d≤1/6) (hg : 1/6≤g)
    (hge : g+d=min (1/3+2*d) (2/3-2*d))
    (hw1 : 0<w1) (hw2 : 0<w2) (hw3 : 0<w3)
    (hw13 : w3*d≤w1/6) (hw23 : w3*d≤w2/6) (hB : 0≤B) :
    IsLeast {V : ℝ | ArbitraryFeasible r d w1 w2 w3 B V}
      (RC122.frontier d g w1 w2 w3 B) := by
  have he : {V : ℝ | ArbitraryFeasible r d w1 w2 w3 B V}=
      {V : ℝ | RC122.Feasible r d w1 w2 w3 B V} := by
    ext V
    exact arbitrary_feasible_iff r d w1 w2 w3 B V
  rw [he]
  exact RC122.exact_full_frontier r d g w1 w2 w3 B hr hd hd' hg hge
    hw1 hw2 hw3 hw13 hw23 hB

end RC159
