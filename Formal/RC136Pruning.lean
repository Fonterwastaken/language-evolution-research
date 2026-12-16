import Mathlib

set_option autoImplicit false
namespace RC136Pruning

inductive Tree (I : Type*)
  | leaf
  | node (q : I) (lo hi : Tree I)

def code {I X : Type*} (p : I → X → Bool) : Tree I → X → List Bool
  | .leaf, _ => []
  | .node q lo hi, x =>
    if p q x then true :: code p hi x else false :: code p lo x

def depth {I : Type*} : Tree I → ℕ
  | .leaf => 0
  | .node _ lo hi => 1+max (depth lo) (depth hi)

def cell {I X : Type*} [DecidableEq X] (p : I → X → Bool)
    (s : Finset X) (q : I) (b : Bool) : Finset X :=
  s.filter (fun x => p q x=b)

def prune {I X : Type*} [DecidableEq X] (p : I → X → Bool) :
    Tree I → Finset X → Tree I
  | .leaf, _ => .leaf
  | .node q lo hi, s =>
    if cell p s q false=∅ then prune p hi (cell p s q true)
    else if cell p s q true=∅ then prune p lo (cell p s q false)
    else .node q (prune p lo (cell p s q false)) (prune p hi (cell p s q true))

theorem cell_mem {I X : Type*} [DecidableEq X] (p : I → X → Bool)
    (s : Finset X) (q : I) (b : Bool) (x : X) :
    x∈cell p s q b ↔ x∈s ∧ p q x=b := by
  simp [cell]

theorem empty_cell_opposite {I X : Type*} [DecidableEq X] (p : I → X → Bool)
    (s : Finset X) (q : I) (b : Bool) (x : X) (hx : x∈s)
    (he : cell p s q b=∅) : p q x= !b := by
  cases b <;> cases h : p q x <;> simp_all
  all_goals
    have hm := (cell_mem p s q _ x).2 ⟨hx,h⟩
    rw [he] at hm
    exact (Finset.not_mem_empty x hm).elim

-- For a fixed policy, its Boolean answer sequence identifies its complete
-- ordered query transcript. Thus this is equality of transcript partitions.
theorem prune_same_partition {I X : Type*} [DecidableEq X]
    (p : I → X → Bool) (t : Tree I) (s : Finset X) (x y : X)
    (hx : x∈s) (hy : y∈s) :
    code p (prune p t s) x=code p (prune p t s) y ↔
      code p t x=code p t y := by
  induction t generalizing s x y with
  | leaf => simp [prune,code]
  | node q lo hi ihlo ihhi =>
    by_cases hL : cell p s q false=∅
    · have hpx : p q x=true := by simpa using empty_cell_opposite p s q false x hx hL
      have hpy : p q y=true := by simpa using empty_cell_opposite p s q false y hy hL
      have hx' := (cell_mem p s q true x).2 ⟨hx,hpx⟩
      have hy' := (cell_mem p s q true y).2 ⟨hy,hpy⟩
      simpa [prune,hL,code,hpx,hpy] using ihhi (cell p s q true) x y hx' hy'
    · by_cases hR : cell p s q true=∅
      · have hpx : p q x=false := by simpa using empty_cell_opposite p s q true x hx hR
        have hpy : p q y=false := by simpa using empty_cell_opposite p s q true y hy hR
        have hx' := (cell_mem p s q false x).2 ⟨hx,hpx⟩
        have hy' := (cell_mem p s q false y).2 ⟨hy,hpy⟩
        simpa [prune,hL,hR,code,hpx,hpy] using ihlo (cell p s q false) x y hx' hy'
      · cases hpx : p q x <;> cases hpy : p q y
        · have hx' := (cell_mem p s q false x).2 ⟨hx,hpx⟩
          have hy' := (cell_mem p s q false y).2 ⟨hy,hpy⟩
          simpa [prune,hL,hR,code,hpx,hpy] using ihlo (cell p s q false) x y hx' hy'
        · simp [prune,hL,hR,code,hpx,hpy]
        · simp [prune,hL,hR,code,hpx,hpy]
        · have hx' := (cell_mem p s q true x).2 ⟨hx,hpx⟩
          have hy' := (cell_mem p s q true y).2 ⟨hy,hpy⟩
          simpa [prune,hL,hR,code,hpx,hpy] using ihhi (cell p s q true) x y hx' hy'

-- Invariant: queries outside the remaining inventory are constant on the cell.
theorem prune_depth_bound {I X : Type*} [DecidableEq I] [DecidableEq X]
    (p : I → X → Bool) (t : Tree I) (s : Finset X) (avail : Finset I)
    (h : ∀ q, q∉avail → ∀ x∈s, ∀ y∈s, p q x=p q y) :
    depth (prune p t s)≤avail.card := by
  induction t generalizing s avail with
  | leaf => simp [prune,depth]
  | node q lo hi ihlo ihhi =>
    have subinv (b : Bool) : ∀ j, j∉avail →
        ∀ x∈cell p s q b, ∀ y∈cell p s q b, p j x=p j y := by
      intro j hj x hx y hy
      exact h j hj x ((cell_mem p s q b x).1 hx).1 y ((cell_mem p s q b y).1 hy).1
    by_cases hL : cell p s q false=∅
    · simpa [prune,hL] using ihhi (cell p s q true) avail (subinv true)
    · by_cases hR : cell p s q true=∅
      · simpa [prune,hL,hR] using ihlo (cell p s q false) avail (subinv false)
      · have hq : q∈avail := by
          by_contra hn
          obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hL
          obtain ⟨y,hy⟩ := Finset.nonempty_iff_ne_empty.mpr hR
          have hx' := (cell_mem p s q false x).1 hx
          have hy' := (cell_mem p s q true y).1 hy
          have hh := h q hn x hx'.1 y hy'.1
          simp [hx'.2,hy'.2] at hh
        have inv' (b : Bool) : ∀ j, j∉avail.erase q →
            ∀ x∈cell p s q b, ∀ y∈cell p s q b, p j x=p j y := by
          intro j hj x hx y hy
          by_cases he : j=q
          · subst j
            exact ((cell_mem p s q b x).1 hx).2.trans ((cell_mem p s q b y).1 hy).2.symm
          · have hn : j∉avail := by
              intro hm
              exact hj (Finset.mem_erase.mpr ⟨he,hm⟩)
            exact subinv b j hn x hx y hy
        have a := ihlo (cell p s q false) (avail.erase q) (inv' false)
        have b := ihhi (cell p s q true) (avail.erase q) (inv' true)
        have hc := Finset.card_erase_of_mem hq
        have hn : 0<avail.card := Finset.card_pos.mpr ⟨q,hq⟩
        simp only [prune,hL,hR,if_false,depth]
        have hh := max_le a b
        omega

theorem full_inventory_depth {I X : Type*} [Fintype I] [DecidableEq I] [DecidableEq X]
    (p : I → X → Bool) (t : Tree I) (s : Finset X) :
    depth (prune p t s)≤Fintype.card I := by
  have h := prune_depth_bound p t s Finset.univ
    (by intro q hq; exact (hq (Finset.mem_univ q)).elim)
  simpa using h

end RC136Pruning
