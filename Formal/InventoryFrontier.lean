import Formal.ActionTV
import Formal.Extremality

set_option autoImplicit false
open scoped BigOperators
namespace RC109
open RC102

-- Actual weighted four-scene instance, p=(1,1,1,2)/5,
-- scores x/3, prices 1,3,5 over 6, meaning b={3}, d={1,2}.
def wt (x : ℕ) : ℕ := if x=3 then 2 else 1
def hnum (x : ℕ) : ℤ := if x=3 then 2 else if x=0 then 0 else -1
def cellReg (t : ℕ) (s : List ℕ) : ℕ :=
  min (s.map (fun x => wt x*(2*x-t))).sum (s.map (fun x => wt x*(t-2*x))).sum
def regNum (t : ℕ) (a : QueryTree) : ℕ := ((partitionOf a).map (cellReg t)).sum
def tvNum (a : QueryTree) : ℕ := ((partitionOf a).map (fun c => ((c.map hnum).sum).natAbs)).sum
def totalReg (a b c : QueryTree) : ℕ := regNum 1 a+regNum 3 b+regNum 5 c
def totalTV (a b c : QueryTree) : ℕ := tvNum a+tvNum b+tvNum c

def rowCheck (inv : List ℕ) (a b c : QueryTree) : Bool :=
  decide (6 ≤ totalTV a b c+2*totalReg a b c ∧
    (injectiveInventory inv = true → 8 ≤ totalTV a b c+2*totalReg a b c) ∧
    (injectiveInventory inv = false → 1 ≤ totalReg a b c))

def checkInv (inv : List ℕ) : Bool :=
  let ts := trees 2 scenes inv
  ts.all (fun a => ts.all (fun b => ts.all (fun c => rowCheck inv a b c)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weighted_inventory_check (inv : List ℕ) (hi : inv ∈ inventories) : checkInv inv = true := by
  simp only [inventories,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst inv <;> decide

theorem weighted_tree_bounds (inv : List ℕ) (a b c : QueryTree) (hi : inv ∈ inventories)
    (ha : legalTree 2 scenes inv a) (hb : legalTree 2 scenes inv b) (hc : legalTree 2 scenes inv c) :
    6 ≤ totalTV a b c+2*totalReg a b c ∧
    (injectiveInventory inv = true → 8 ≤ totalTV a b c+2*totalReg a b c) ∧
    (injectiveInventory inv = false → 1 ≤ totalReg a b c) := by
  have h := weighted_inventory_check inv hi
  unfold checkInv at h
  have h1 := all_true_of_mem (trees 2 scenes inv) _ a (legal_tree_mem _ _ _ _ ha) h
  have h2 := all_true_of_mem (trees 2 scenes inv) _ b (legal_tree_mem _ _ _ _ hb) h1
  have h3 := all_true_of_mem (trees 2 scenes inv) _ c (legal_tree_mem _ _ _ _ hc) h2
  exact of_decide_eq_true h3

-- Four endpoints, each from an actual legal policy on one of two fixed inventories.
def q (b : ℕ) : QueryTree := .split b .leaf .leaf
def a0 : QueryTree := .split 12 (q 6) .leaf
def b0 : QueryTree := q 12
def c0 : QueryTree := .split 12 (q 6) (q 6)
def d0 : QueryTree := .leaf
def a1 : QueryTree := q 14
def b1 : QueryTree := .split 14 .leaf (q 2)

theorem witness_A_zero :
    legalTree 2 scenes [6,12] a0 ∧ legalTree 2 scenes [6,12] b0 ∧ legalTree 2 scenes [6,12] c0 ∧
    totalReg a0 b0 c0=0 ∧ totalTV a0 b0 c0=8 := by
  refine ⟨mem_legal_tree _ _ _ _ (by decide),mem_legal_tree _ _ _ _ (by decide),mem_legal_tree _ _ _ _ (by decide),?_⟩
  decide

theorem witness_A_cost :
    legalTree 2 scenes [6,12] d0 ∧ legalTree 2 scenes [6,12] b0 ∧ legalTree 2 scenes [6,12] d0 ∧
    totalReg d0 b0 d0=3 ∧ totalTV d0 b0 d0=2 := by
  refine ⟨mem_legal_tree _ _ _ _ (by decide),mem_legal_tree _ _ _ _ (by decide),mem_legal_tree _ _ _ _ (by decide),?_⟩
  decide

theorem witness_B_entry :
    legalTree 2 scenes [2,14] a1 ∧ legalTree 2 scenes [2,14] b1 ∧ legalTree 2 scenes [2,14] b1 ∧
    totalReg a1 b1 b1=1 ∧ totalTV a1 b1 b1=4 := by
  refine ⟨mem_legal_tree _ _ _ _ (by decide),mem_legal_tree _ _ _ _ (by decide),mem_legal_tree _ _ _ _ (by decide),?_⟩
  decide

theorem witness_B_hide :
    legalTree 2 scenes [2,14] a1 ∧ legalTree 2 scenes [2,14] a1 ∧ legalTree 2 scenes [2,14] d0 ∧
    totalReg a1 a1 d0=3 ∧ totalTV a1 a1 d0=0 := by
  refine ⟨mem_legal_tree _ _ _ _ (by decide),mem_legal_tree _ _ _ _ (by decide),mem_legal_tree _ _ _ _ (by decide),?_⟩
  decide

-- Finite public mixtures: scaled cost/TV are convex averages on one fixed inventory.
theorem weighted_mixture_bound {I : Type*} [Fintype I] (w r v : I → ℝ) (k : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i=1) (h : ∀ i,k ≤ v i+2*r i) :
    k ≤ (∑ i,w i*v i)+2*(∑ i,w i*r i) := by
  calc
    k = ∑ i,w i*k := by rw [← Finset.sum_mul,hs,one_mul]
    _ ≤ ∑ i,w i*(v i+2*r i) := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
    _ = ∑ i,(w i*v i+2*(w i*r i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]

theorem weighted_mixture_min_regret {I : Type*} [Fintype I] (w r : I → ℝ)
    (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i=1) (h : ∀ i,1 ≤ r i) :
    1 ≤ ∑ i,w i*r i := by
  calc
    1 = ∑ i,w i*1 := by simp [hs]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))

-- The discontinuity at budget 1/90 is genuine for a fixed dictionary; these
-- hypotheses are the scaled consequences of weighted_tree_bounds and the mixture lemmas.
theorem sharp_lower_piece (R V B : ℝ) (inj : Bool) (hR : R ≤ B) (hV : 0 ≤ V)
    (hbase : 6 ≤ 15*V+180*R) (hinj : inj=true → 8 ≤ 15*V+180*R)
    (hnon : inj=false → 1/90 ≤ R) :
    (if B < 1/90 then 8/15-12*B else max 0 (2/5-12*B)) ≤ V := by
  split_ifs with h
  · have hi : inj=true := by cases inj <;> simp_all <;> linarith
    have he := hinj hi
    linarith
  · exact max_le hV (by linarith)

theorem low_segment_attain (B : ℝ) (hB : 0 ≤ B) (hb : B ≤ 1/30) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ*(1/30)=B ∧
      (1-θ)*(8/15)+θ*(2/15)=8/15-12*B := by
  refine ⟨30*B,by linarith,by linarith,by ring,by ring⟩

theorem high_segment_attain (B : ℝ) (hB : 1/90 ≤ B) (hb : B ≤ 1/30) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (1-θ)*(1/90)+θ*(1/30)=B ∧
      (1-θ)*(4/15)=2/5-12*B := by
  refine ⟨45*(B-1/90),by linarith,by linarith,by ring,by ring⟩

-- A finite family of distinct threshold cuts requires at least that many
-- root predicates if every threshold must be decided by exactly that root.
theorem cut_budget {P I X : Type*} [Fintype P] [Fintype I]
    (cut : P → X → Bool) (pred : I → X → Bool) (root : P → I)
    (hc : Function.Injective cut) (hr : ∀ t,pred (root t)=cut t) :
    Fintype.card P ≤ Fintype.card I := by
  apply Fintype.card_le_of_injective root
  intro a b h
  apply hc
  rw [← hr a,← hr b,h]

theorem code_capacity {X I : Type*} [Fintype X] [Fintype I]
    (code : X → I → Bool) (hi : Function.Injective code) : Fintype.card X ≤ 2^(Fintype.card I) := by
  classical
  simpa using Fintype.card_le_of_injective code hi

end RC109
