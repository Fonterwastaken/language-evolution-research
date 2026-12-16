import Formal.QueryInfo

set_option autoImplicit false
open scoped BigOperators
namespace RC110
open RC102 RC109

-- Explicit attainable values: finite mixtures of legal normalized policy triples,
-- one fixed inventory, regret measured in 1/90 and labelled TV in 1/15.
def Feasible (B V : ℝ) : Prop :=
  ∃ inv ∈ inventories, ∃ n : ℕ, ∃ (a b c : Fin n → QueryTree) (w : Fin n → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∀ i, legalTree 2 scenes inv (a i) ∧ legalTree 2 scenes inv (b i) ∧ legalTree 2 scenes inv (c i)) ∧
    (∑ i, w i * (totalReg (a i) (b i) (c i) : ℝ)) ≤ 90*B ∧
    (∑ i, w i * (totalTV (a i) (b i) (c i) : ℝ)) = 15*V

noncomputable def frontier (B : ℝ) : ℝ :=
  if B < 1/90 then 8/15-12*B else max 0 (2/5-12*B)

theorem feasible_lower (B V : ℝ) (h : Feasible B V) : frontier B ≤ V := by
  obtain ⟨inv, hi, n, a, b, c, w, hw, hs, hl, hR, hV⟩ := h
  let r : Fin n → ℝ := fun i => totalReg (a i) (b i) (c i)
  let v : Fin n → ℝ := fun i => totalTV (a i) (b i) (c i)
  change (∑ i, w i * r i) ≤ 90*B at hR
  change (∑ i, w i * v i) = 15*V at hV
  have bounds (i : Fin n) := weighted_tree_bounds inv (a i) (b i) (c i) hi (hl i).1 (hl i).2.1 (hl i).2.2
  have hb : ∀ i, (6 : ℝ) ≤ v i + 2*r i := by
    intro i
    dsimp [v, r]
    exact_mod_cast (bounds i).1
  have hbase := weighted_mixture_bound w r v 6 hw hs hb
  have hpos : 0 ≤ ∑ i, w i * v i := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hw i) (by dsimp [v]; positivity)
  have hVpos : 0 ≤ V := by linarith
  by_cases hB : B < 1/90
  · have hinj : injectiveInventory inv = true := by
      cases he : injectiveInventory inv with
      | true => rfl
      | false =>
        have hn : ∀ i, (1 : ℝ) ≤ r i := by
          intro i
          dsimp [r]
          exact_mod_cast (bounds i).2.2 he
        have hmin := weighted_mixture_min_regret w r hw hs hn
        exfalso
        linarith
    have hh : ∀ i, (8 : ℝ) ≤ v i + 2*r i := by
      intro i
      dsimp [v,r]
      exact_mod_cast (bounds i).2.1 hinj
    have hmix := weighted_mixture_bound w r v 8 hw hs hh
    simp only [frontier, if_pos hB]
    linarith
  · simp only [frontier, if_neg hB]
    exact max_le hVpos (by linarith)

theorem feasible_mix (inv : List ℕ) (hi : inv ∈ inventories)
    (a b c d e f : QueryTree) (θ B V : ℝ)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (ha : legalTree 2 scenes inv a) (hb : legalTree 2 scenes inv b)
    (hc : legalTree 2 scenes inv c) (hd : legalTree 2 scenes inv d)
    (he : legalTree 2 scenes inv e) (hf : legalTree 2 scenes inv f)
    (hR : (1-θ)*(totalReg a b c : ℝ)+θ*(totalReg d e f : ℝ) ≤ 90*B)
    (hV : (1-θ)*(totalTV a b c : ℝ)+θ*(totalTV d e f : ℝ) = 15*V) :
    Feasible B V := by
  refine ⟨inv,hi,2,fun i => if i=0 then a else d,fun i => if i=0 then b else e,
    fun i => if i=0 then c else f,fun i => if i=0 then 1-θ else θ,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_two]
  · intro i
    fin_cases i <;> simp [ha,hb,hc,hd,he,hf]
  · simpa [Fin.sum_univ_two] using hR
  · simpa [Fin.sum_univ_two] using hV

theorem frontier_attained (B : ℝ) (hB : 0 ≤ B) : Feasible B (frontier B) := by
  obtain ⟨ha,hb,hc,hrA,hvA⟩ := witness_A_zero
  obtain ⟨hd,he,hf,hrD,hvD⟩ := witness_A_cost
  obtain ⟨hg,hh,hi,hrG,hvG⟩ := witness_B_entry
  obtain ⟨hj,hk,hl,hrJ,hvJ⟩ := witness_B_hide
  by_cases h : B < 1/90
  · simp only [frontier,if_pos h]
    apply feasible_mix [6,12] (by decide) a0 b0 c0 d0 b0 d0 (30*B) B (8/15-12*B)
      (by linarith) (by linarith) ha hb hc hd he hf
    · rw [hrA,hrD]
      norm_num
      linarith
    · rw [hvA,hvD]
      norm_num
      linarith
  · have hlow : 1/90 ≤ B := le_of_not_gt h
    simp only [frontier,if_neg h]
    by_cases hupper : B ≤ 1/30
    · rw [max_eq_right (by linarith : 0 ≤ 2/5-12*B)]
      apply feasible_mix [2,14] (by decide) a1 b1 b1 a1 a1 d0 (45*(B-1/90)) B (2/5-12*B)
        (by linarith) (by linarith) hg hh hi hj hk hl
      · rw [hrG,hrJ]
        norm_num
        linarith
      · rw [hvG,hvJ]
        norm_num
        linarith
    · rw [max_eq_left (by linarith : 2/5-12*B ≤ 0)]
      apply feasible_mix [2,14] (by decide) a1 a1 d0 a1 a1 d0 0 B 0
        (by norm_num) (by norm_num) hj hk hl hj hk hl
      · rw [hrJ]
        norm_num
        linarith
      · rw [hvJ]
        norm_num

theorem exact_frontier (B : ℝ) (hB : 0 ≤ B) :
    IsLeast {V : ℝ | Feasible B V} (frontier B) := by
  exact ⟨frontier_attained B hB, fun _ h => feasible_lower B _ h⟩

-- For a fixed trace the compatible scene mass has one contrast sign.
-- Adding the independent tree tag preserves the absolute contrast.
theorem hidden_tag_abs {I : Type*} [Fintype I] (w : I → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    |∑ i, w i*c| = ∑ i, |w i*c| := by
  rw [← Finset.sum_mul,abs_mul,abs_of_nonneg (Finset.sum_nonneg (fun i _ => hw i)),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [abs_mul,abs_of_nonneg (hw i)]

end RC110
