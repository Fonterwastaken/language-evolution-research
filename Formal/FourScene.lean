import Mathlib
import Formal.Semantic

set_option autoImplicit false
namespace RC102

-- The exact four-scene midpoint experiment. Masks are canonical modulo complement
-- (scene 0 always has bit 0). Price numerators are 1, 3, 5 over 6.
inductive QueryTree where
  | leaf : QueryTree
  | split : ℕ → QueryTree → QueryTree → QueryTree
  deriving DecidableEq, Repr

def scenes : List ℕ := [0,1,2,3]
def leftCell (s : List ℕ) (b : ℕ) : List ℕ := s.filter (fun x => b / 2^x % 2 == 0)
def rightCell (s : List ℕ) (b : ℕ) : List ℕ := s.filter (fun x => b / 2^x % 2 == 1)
def removeBit (inv : List ℕ) (b : ℕ) : List ℕ := inv.filter (fun a => a != b)

-- All non-redundant, non-repeated deterministic queries of bounded depth.
def trees : ℕ → List ℕ → List ℕ → List QueryTree
  | 0, _, _ => [.leaf]
  | n+1, s, inv => .leaf :: inv.flatMap (fun b =>
      if leftCell s b = [] ∨ rightCell s b = [] then [] else
        (trees n (leftCell s b) (removeBit inv b)).flatMap (fun l =>
          (trees n (rightCell s b) (removeBit inv b)).map (fun r => .split b l r)))

-- Independent recursive specification: the enumerator is exhaustive for this syntax.
def legalTree : ℕ → List ℕ → List ℕ → QueryTree → Prop
  | 0, _, _, .leaf => True
  | 0, _, _, .split _ _ _ => False
  | _+1, _, _, .leaf => True
  | n+1, s, inv, .split b l r =>
      b ∈ inv ∧ leftCell s b ≠ [] ∧ rightCell s b ≠ [] ∧
      legalTree n (leftCell s b) (removeBit inv b) l ∧
      legalTree n (rightCell s b) (removeBit inv b) r

theorem legal_tree_mem (n : ℕ) (s inv : List ℕ) (t : QueryTree)
    (h : legalTree n s inv t) : t ∈ trees n s inv := by
  induction n generalizing s inv t with
  | zero => cases t <;> simp [legalTree, trees] at h ⊢
  | succ n ih =>
    cases t with
    | leaf => simp [trees]
    | split b l r =>
      simp only [legalTree] at h
      obtain ⟨hb, hl, hr, htl, htr⟩ := h
      simp only [trees, List.mem_cons]
      right
      apply List.mem_flatMap.mpr
      refine ⟨b, hb, ?_⟩
      rw [if_neg (not_or.mpr ⟨hl,hr⟩)]
      apply List.mem_flatMap.mpr
      refine ⟨l, ih _ _ _ htl, ?_⟩
      exact List.mem_map.mpr ⟨r, ih _ _ _ htr, rfl⟩

theorem mem_legal_tree (n : ℕ) (s inv : List ℕ) (t : QueryTree)
    (h : t ∈ trees n s inv) : legalTree n s inv t := by
  induction n generalizing s inv t with
  | zero => simp [trees] at h; subst t; simp [legalTree]
  | succ n ih =>
    simp only [trees, List.mem_cons] at h
    rcases h with h | h
    · subst t; simp [legalTree]
    · obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp h
      by_cases hbad : leftCell s b = [] ∨ rightCell s b = []
      · simp [hbad] at hm
      · rw [if_neg hbad] at hm
        obtain ⟨l,hl,hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
        subst t
        obtain ⟨hleft,hright⟩ := not_or.mp hbad
        exact ⟨hb,hleft,hright,ih _ _ _ hl,ih _ _ _ hr⟩

-- Regret units: one price-conditional scene-price error has denominator 24;
-- averaging three prices gives denominator 72. Paid-read count has denominator 12.
structure PhaseStats where
  regret : ℕ
  paid : ℕ
  leaves : ℕ
  deriving DecidableEq, Repr

def addStats (a b : PhaseStats) : PhaseStats :=
  ⟨a.regret+b.regret, a.paid+b.paid, a.leaves+b.leaves⟩

def leafRegret (s : List ℕ) (t : ℕ) : ℕ :=
  min (s.map (fun x => 2*x-t)).sum (s.map (fun x => t-2*x)).sum

def treeStats : QueryTree → List ℕ → ℕ → Bool → PhaseStats
  | .leaf, s, t, _ => ⟨leafRegret s t, 0, 1⟩
  | .split b l r, s, t, paid =>
    let x := treeStats l (leftCell s b) t true
    let y := treeStats r (rightCell s b) t true
    ⟨x.regret+y.regret, x.paid+y.paid+(if paid then s.length else 0), x.leaves+y.leaves⟩

def policyStats (a b c : QueryTree) : PhaseStats :=
  addStats (addStats (treeStats a scenes 1 false) (treeStats b scenes 3 false))
    (treeStats c scenes 5 false)

def inventories : List (List ℕ) := [[],[2],[4],[6],[8],[10],[12],[14],
  [2,4],[2,6],[2,8],[2,10],[2,12],[2,14],
  [4,6],[4,8],[4,10],[4,12],[4,14],
  [6,8],[6,10],[6,12],[6,14],[8,10],[8,12],[8,14],[10,12],[10,14],[12,14]]

def rowsFor (inv : List ℕ) : List PhaseStats :=
  let ts := trees 2 scenes inv
  ts.flatMap (fun a => ts.flatMap (fun b => ts.map (fun c => policyStats a b c)))

def validStats (inv : List ℕ) (s : PhaseStats) : Prop := inv ∈ inventories ∧ s ∈ rowsFor inv

theorem legal_policy_stats (inv : List ℕ) (a b c : QueryTree)
    (hi : inv ∈ inventories) (ha : legalTree 2 scenes inv a)
    (hb : legalTree 2 scenes inv b) (hc : legalTree 2 scenes inv c) :
    validStats inv (policyStats a b c) := by
  refine ⟨hi, ?_⟩
  unfold rowsFor
  apply List.mem_flatMap.mpr
  refine ⟨a, legal_tree_mem _ _ _ _ ha, ?_⟩
  apply List.mem_flatMap.mpr
  exact ⟨b, legal_tree_mem _ _ _ _ hb, List.mem_map.mpr ⟨c,legal_tree_mem _ _ _ _ hc,rfl⟩⟩

def cutInventory (inv : List ℕ) : Bool := inv.length == 2 && inv.all (fun b => [8,12,14].contains b)
def injectiveInventory (inv : List ℕ) : Bool :=
  ((scenes.map (fun x => inv.map (fun b => b / 2^x % 2))).eraseDups).length == 4

abbrev phaseProperty (inv : List ℕ) (s : PhaseStats) : Prop :=
    (s.regret = 0 → 4 ≤ s.paid) ∧
    (s.regret = 0 ∧ s.paid = 4 → s.leaves = 8 ∧ injectiveInventory inv = true ∧ cutInventory inv = false) ∧
    (s.regret = 1 ∧ s.paid = 0 → 5 ≤ s.leaves ∧ s.leaves ≤ 6 ∧ cutInventory inv = true)

def phaseCheck (inv : List ℕ) (s : PhaseStats) : Bool := decide (phaseProperty inv s)

theorem all_true_of_mem {α : Type*} (xs : List α) (f : α → Bool) (x : α)
    (hx : x ∈ xs) (h : xs.all f = true) : f x = true := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.mem_cons] at hx
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases hx with rfl | hx
    · exact h.1
    · exact ih hx h.2

-- Exhaustive finite kernel reduction, split into 29 independent small cases.
-- No floating-point arithmetic or external enumeration oracle.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inventory_check (inv : List ℕ) (hi : inv ∈ inventories) :
    (rowsFor inv).all (phaseCheck inv) = true := by
  simp only [inventories, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst inv <;> decide

theorem finite_phase_property (inv : List ℕ) (s : PhaseStats)
    (h : validStats inv s) : phaseProperty inv s := by
  have he := all_true_of_mem (rowsFor inv) (phaseCheck inv) s h.2 (inventory_check inv h.1)
  unfold phaseCheck at he
  exact of_decide_eq_true he

noncomputable def phaseCost (g : ℝ) (s : PhaseStats) : ℝ := (s.regret : ℝ)/72 + g*(s.paid : ℝ)/12

def finiteOptimal (g : ℝ) (inv : List ℕ) (s : PhaseStats) : Prop :=
  validStats inv s ∧ ∀ j t, validStats j t → phaseCost g s ≤ phaseCost g t

-- Witnesses from actual legal trees, not a separately stipulated loss frontier.
theorem low_witness : validStats [6,12] ⟨0,4,8⟩ := by
  let a : QueryTree := .split 12 (.split 6 .leaf .leaf) .leaf
  let b : QueryTree := .split 12 .leaf .leaf
  let c : QueryTree := .split 6 (.split 12 .leaf .leaf) .leaf
  have h := legal_policy_stats [6,12] a b c (by decide)
    (mem_legal_tree 2 scenes [6,12] a (by decide))
    (mem_legal_tree 2 scenes [6,12] b (by decide))
    (mem_legal_tree 2 scenes [6,12] c (by decide))
  have he : policyStats a b c = ⟨0,4,8⟩ := by decide
  rw [he] at h
  exact h

theorem high_witness : validStats [8,14] ⟨1,0,6⟩ := by
  let a : QueryTree := .split 14 .leaf .leaf
  let b : QueryTree := .split 8 .leaf .leaf
  have h := legal_policy_stats [8,14] a b b (by decide)
    (mem_legal_tree 2 scenes [8,14] a (by decide))
    (mem_legal_tree 2 scenes [8,14] b (by decide))
    (mem_legal_tree 2 scenes [8,14] b (by decide))
  have he : policyStats a b b = ⟨1,0,6⟩ := by decide
  rw [he] at h
  exact h

theorem phase_lower (inv : List ℕ) (s : PhaseStats) (h : validStats inv s)
    (g : ℝ) (hg : 0 ≤ g) : min (g/3) (1/72) ≤ phaseCost g s := by
  by_cases hr : s.regret = 0
  · have hn := (finite_phase_property inv s h).1 hr
    have hp : (4:ℝ) ≤ (s.paid:ℝ) := by exact_mod_cast hn
    have hm := mul_nonneg hg (sub_nonneg.mpr hp)
    apply le_trans (min_le_left _ _)
    unfold phaseCost
    rw [hr]
    norm_num
    nlinarith only [hm]
  · have hn : 1 ≤ s.regret := by omega
    have hp : (1:ℝ) ≤ (s.regret:ℝ) := by exact_mod_cast hn
    have hz : (0:ℝ) ≤ (s.paid:ℝ) := by positivity
    have hm := mul_nonneg hg hz
    apply le_trans (min_le_right _ _)
    unfold phaseCost
    nlinarith only [hp, hm]

theorem low_is_optimal (g : ℝ) (hg : 0 ≤ g) (h : g ≤ 1/24) :
    finiteOptimal g [6,12] ⟨0,4,8⟩ := by
  refine ⟨low_witness, ?_⟩
  intro j t ht
  have hl := phase_lower j t ht g hg
  rw [min_eq_left (show g/3 ≤ (1/72:ℝ) by linarith)] at hl
  calc
    phaseCost g ⟨0,4,8⟩ = g/3 := by norm_num [phaseCost] <;> ring
    _ ≤ _ := hl

theorem high_is_optimal (g : ℝ) (h : 1/24 ≤ g) :
    finiteOptimal g [8,14] ⟨1,0,6⟩ := by
  refine ⟨high_witness, ?_⟩
  intro j t ht
  have hl := phase_lower j t ht g (by linarith)
  rw [min_eq_right (show (1/72:ℝ) ≤ g/3 by linarith)] at hl
  calc
    phaseCost g ⟨1,0,6⟩ = 1/72 := by norm_num [phaseCost]
    _ ≤ _ := hl

theorem low_all_optima (g : ℝ) (hg : 0 < g) (hhi : g < 1/24)
    (inv : List ℕ) (s : PhaseStats) (h : finiteOptimal g inv s) :
    s.regret = 0 ∧ s.paid = 4 ∧ s.leaves = 8 ∧ injectiveInventory inv = true ∧ cutInventory inv = false := by
  have hc : phaseCost g s ≤ g/3 := calc
    _ ≤ phaseCost g ⟨0,4,8⟩ := h.2 [6,12] ⟨0,4,8⟩ low_witness
    _ = _ := by norm_num [phaseCost] <;> ring
  have hr : s.regret = 0 := by
    by_contra hn
    have hn' : 1 ≤ s.regret := by omega
    have hR : (1:ℝ) ≤ (s.regret:ℝ) := by exact_mod_cast hn'
    have hp : (0:ℝ) ≤ (s.paid:ℝ) := by positivity
    have hm := mul_nonneg (le_of_lt hg) hp
    unfold phaseCost at hc
    nlinarith only [hc,hR,hm,hhi]
  have prop := finite_phase_property inv s h.1
  have hp : s.paid = 4 := by
    have hlo := prop.1 hr
    by_contra hn
    have hn' : 5 ≤ s.paid := by omega
    have hQ : (5:ℝ) ≤ (s.paid:ℝ) := by exact_mod_cast hn'
    have hpos : 0 < g*((s.paid:ℝ)-4) := mul_pos hg (by linarith)
    unfold phaseCost at hc
    rw [hr] at hc
    norm_num at hc
    nlinarith only [hc,hpos]
  exact ⟨hr,hp,prop.2.1 ⟨hr,hp⟩⟩

theorem high_all_optima (g : ℝ) (hg : 1/24 < g)
    (inv : List ℕ) (s : PhaseStats) (h : finiteOptimal g inv s) :
    s.regret = 1 ∧ s.paid = 0 ∧ 5 ≤ s.leaves ∧ s.leaves ≤ 6 ∧ cutInventory inv = true := by
  have hc : phaseCost g s ≤ 1/72 := calc
    _ ≤ phaseCost g ⟨1,0,6⟩ := h.2 [8,14] ⟨1,0,6⟩ high_witness
    _ = _ := by norm_num [phaseCost]
  have prop := finite_phase_property inv s h.1
  have hR : 1 ≤ s.regret := by
    by_contra hn
    have hr : s.regret=0 := by omega
    have hp := prop.1 hr
    have hQ : (4:ℝ) ≤ (s.paid:ℝ) := by exact_mod_cast hp
    have hm := mul_nonneg (show 0≤g by linarith) (sub_nonneg.mpr hQ)
    unfold phaseCost at hc
    rw [hr] at hc
    norm_num at hc
    nlinarith only [hc,hm,hg]
  have hr : s.regret = 1 := by
    by_contra hn
    have hn' : 2 ≤ s.regret := by omega
    have hQ : (2:ℝ) ≤ (s.regret:ℝ) := by exact_mod_cast hn'
    have hp : (0:ℝ) ≤ (s.paid:ℝ) := by positivity
    have hm := mul_nonneg (show 0≤g by linarith) hp
    unfold phaseCost at hc
    nlinarith only [hc,hQ,hm]
  have hp : s.paid = 0 := by
    by_contra hn
    have hn' : 1 ≤ s.paid := by omega
    have hQ : (1:ℝ) ≤ (s.paid:ℝ) := by exact_mod_cast hn'
    have hm := mul_pos (show 0<g by linarith) (show (0:ℝ)<(s.paid:ℝ) by linarith)
    unfold phaseCost at hc
    rw [hr] at hc
    norm_num at hc
    nlinarith only [hc,hm]
  exact ⟨hr,hp,prop.2.2 ⟨hr,hp⟩⟩

theorem phase_coexistence : finiteOptimal (1/24) [6,12] ⟨0,4,8⟩ ∧
    finiteOptimal (1/24) [8,14] ⟨1,0,6⟩ := by
  exact ⟨low_is_optimal _ (by norm_num) le_rfl, high_is_optimal _ le_rfl⟩

-- Explicit tree realizations of A, B and H, including their observable partitions.
def t12 : QueryTree := .split 12 .leaf .leaf
def tA1 : QueryTree := .split 12 (.split 6 .leaf .leaf) .leaf
def tMixed : QueryTree := .split 6 (.split 12 .leaf .leaf) .leaf
def tB3 : QueryTree := .split 12 .leaf (.split 6 .leaf .leaf)
def tH1 : QueryTree := .split 14 .leaf .leaf
def tH3 : QueryTree := .split 8 .leaf .leaf

def terminalCells : QueryTree → List ℕ → List (List ℕ)
  | .leaf, s => [s]
  | .split b l r, s => terminalCells l (leftCell s b) ++ terminalCells r (rightCell s b)

def canonicalCells (cs : List (List ℕ)) : List (List ℕ) :=
  scenes.flatMap (fun x => cs.filter (fun c => c.head? == some x))

def partitionOf (t : QueryTree) : List (List ℕ) := canonicalCells (terminalCells t scenes)

theorem semantic_tree_membership :
    tA1 ∈ trees 2 scenes [6,12] ∧ t12 ∈ trees 2 scenes [6,12] ∧
    tMixed ∈ trees 2 scenes [6,12] ∧ tB3 ∈ trees 2 scenes [6,12] ∧
    tH1 ∈ trees 2 scenes [8,14] ∧ tH3 ∈ trees 2 scenes [8,14] := by decide

theorem semantic_tree_partitions :
    [partitionOf tA1, partitionOf t12, partitionOf tMixed] = PA ∧
    [partitionOf tMixed, partitionOf t12, partitionOf tB3] = PB ∧
    [partitionOf tH1, partitionOf tH3, partitionOf tH3] = PH := by decide

theorem semantic_tree_costs :
    policyStats tA1 t12 tMixed = ⟨0,4,8⟩ ∧
    policyStats tMixed t12 tB3 = ⟨0,4,8⟩ ∧
    policyStats tH1 tH3 tH3 = ⟨1,0,6⟩ := by decide

theorem semantic_low_trees_optimal (g : ℝ) (hg : 0 ≤ g) (hhi : g ≤ 1/24) :
    finiteOptimal g [6,12] (policyStats tA1 t12 tMixed) ∧
    finiteOptimal g [6,12] (policyStats tMixed t12 tB3) := by
  obtain ⟨ha,hb,_⟩ := semantic_tree_costs
  rw [ha,hb]
  exact ⟨low_is_optimal g hg hhi,low_is_optimal g hg hhi⟩

theorem semantic_high_tree_optimal (g : ℝ) (hg : 1/24 ≤ g) :
    finiteOptimal g [8,14] (policyStats tH1 tH3 tH3) := by
  obtain ⟨_,_,hh⟩ := semantic_tree_costs
  rw [hh]
  exact high_is_optimal g hg

-- All-optima scene-return separation, under the uniform prior / full transcript
-- interpretation proved in the manuscript: each terminal cell contributes 1/4.
theorem finite_scene_gap (gl gh : ℝ) (hl : 0 < gl) (hl' : gl < 1/24) (hh : 1/24 < gh)
    (il ih : List ℕ) (sl sh : PhaseStats)
    (ol : finiteOptimal gl il sl) (oh : finiteOptimal gh ih sh) :
    (1/6 : ℝ) ≤ (sl.leaves:ℝ)/12 - (sh.leaves:ℝ)/12 := by
  have hL := (low_all_optima gl hl hl' il sl ol).2.2.1
  have hH := (high_all_optima gh hh ih sh oh).2.2.2.1
  have hc : (sh.leaves:ℝ) ≤ 6 := by exact_mod_cast hH
  rw [hL]
  push_cast
  linarith

end RC102
