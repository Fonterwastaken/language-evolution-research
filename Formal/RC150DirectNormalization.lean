import Formal.RC145RawFeasible
import Formal.RC136Pruning

set_option autoImplicit false
namespace RC150
open RC102 RC109

-- Normalize the actual QueryTree used in RC122, not an isomorphic generic
-- tree with an unproved identification of its terminal cells.
def usesOnly (inv : List ℕ) : QueryTree → Prop
  | .leaf => True
  | .split b l r => b ∈ inv ∧ usesOnly inv l ∧ usesOnly inv r

def normalized : QueryTree → List ℕ → QueryTree
  | .leaf, _ => .leaf
  | .split b l r, s =>
    if leftCell s b=[] then normalized r s
    else if rightCell s b=[] then normalized l s
    else .split b (normalized l (leftCell s b)) (normalized r (rightCell s b))

def liveCells (t : QueryTree) (s : List ℕ) : List (List ℕ) :=
  (terminalCells t s).filter (fun c => !c.isEmpty)

theorem left_empty_right_full (s : List ℕ) (b : ℕ) (h : leftCell s b=[]) :
    rightCell s b=s := by
  unfold leftCell at h
  unfold rightCell
  apply List.filter_eq_self.mpr
  intro x hx
  have hn := List.filter_eq_nil_iff.mp h x hx
  have hz : b/2^x%2≠0 := by simpa using hn
  have ho : b/2^x%2=1 := by omega
  simp [ho]

theorem right_empty_left_full (s : List ℕ) (b : ℕ) (h : rightCell s b=[]) :
    leftCell s b=s := by
  unfold rightCell at h
  unfold leftCell
  apply List.filter_eq_self.mpr
  intro x hx
  have hn := List.filter_eq_nil_iff.mp h x hx
  have hz : b/2^x%2≠1 := by simpa using hn
  have ho : b/2^x%2=0 := by omega
  simp [ho]

theorem live_split (b : ℕ) (l r : QueryTree) (s : List ℕ) :
    liveCells (.split b l r) s=liveCells l (leftCell s b)++liveCells r (rightCell s b) := by
  simp [liveCells,terminalCells,List.filter_append]

theorem live_empty (t : QueryTree) : liveCells t []=[] := by
  induction t with
  | leaf => simp [liveCells,terminalCells]
  | split b l r ihl ihr =>
    rw [live_split]
    simp [leftCell,rightCell,ihl,ihr]

theorem normalized_live (t : QueryTree) (s : List ℕ) :
    liveCells (normalized t s) s=liveCells t s := by
  induction t generalizing s with
  | leaf => rfl
  | split b l r ihl ihr =>
    by_cases hL : leftCell s b=[]
    · rw [normalized,if_pos hL,live_split,hL,live_empty,
        left_empty_right_full s b hL,List.nil_append]
      exact ihr s
    · by_cases hR : rightCell s b=[]
      · rw [normalized,if_neg hL,if_pos hR,live_split,hR,live_empty,
          right_empty_left_full s b hR,List.append_nil]
        exact ihl s
      · rw [normalized,if_neg hL,if_neg hR,live_split,live_split,ihl,ihr]

theorem canonical_live (t : QueryTree) (s : List ℕ) :
    canonicalCells (liveCells t s)=canonicalCells (terminalCells t s) := by
  unfold canonicalCells liveCells
  simp only [List.filter_filter]
  have h (x : ℕ) : (fun c : List ℕ => (c.head?==some x) && !c.isEmpty)=
      (fun c : List ℕ => c.head?==some x) := by
    funext c
    cases c <;> simp
  simp only [h]

theorem normalized_partition (t : QueryTree) :
    partitionOf (normalized t scenes)=partitionOf t := by
  unfold partitionOf
  rw [← canonical_live,normalized_live,canonical_live]

theorem remove_length_lt (inv : List ℕ) (b : ℕ) (hb : b ∈ inv) :
    (removeBit inv b).length < inv.length := by
  unfold removeBit
  have hle := List.length_filter_le (fun a : ℕ => a != b) inv
  by_contra hn
  have he : (inv.filter (fun a : ℕ => a != b)).length=inv.length := by omega
  have hh := List.length_filter_eq_length_iff.mp he b hb
  simp at hh

theorem legal_depth_mono (n m : ℕ) (s inv : List ℕ) (t : QueryTree)
    (hn : n ≤ m) (h : legalTree n s inv t) : legalTree m s inv t := by
  induction t generalizing n m s inv with
  | leaf => cases m <;> simp [legalTree]
  | split b l r ihl ihr =>
    cases n with
    | zero => simp [legalTree] at h
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        change b∈inv ∧ leftCell s b≠[] ∧ rightCell s b≠[] ∧
          legalTree n (leftCell s b) (removeBit inv b) l ∧
          legalTree n (rightCell s b) (removeBit inv b) r at h
        have hnm : n ≤ m := by omega
        exact ⟨h.1,h.2.1,h.2.2.1,ihl _ _ _ _ hnm h.2.2.2.1,
          ihr _ _ _ _ hnm h.2.2.2.2⟩

-- Unavailable original predicates are constant on the current cell.
def invariant (orig avail s : List ℕ) : Prop :=
  ∀ b∈orig, b∉avail → ∀ x∈s, ∀ y∈s, b/2^x%2=b/2^y%2

theorem normalized_legal (orig avail s : List ℕ) (t : QueryTree)
    (hu : usesOnly orig t) (hconst : invariant orig avail s) :
    legalTree avail.length s avail (normalized t s) := by
  induction t generalizing avail s with
  | leaf => cases h : avail.length <;> simp [normalized,legalTree,h]
  | split b l r ihl ihr =>
    change b∈orig ∧ usesOnly orig l ∧ usesOnly orig r at hu
    by_cases hL : leftCell s b=[]
    · simpa only [normalized,if_pos hL] using ihr avail s hu.2.2 hconst
    · by_cases hR : rightCell s b=[]
      · simpa only [normalized,if_neg hL,if_pos hR] using ihl avail s hu.2.1 hconst
      · have hb : b ∈ avail := by
          by_contra hn
          obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hL
          obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hR
          have hx' : x∈s ∧ b/2^x%2=0 := by simpa [leftCell] using hx
          have hy' : y∈s ∧ b/2^y%2=1 := by simpa [rightCell] using hy
          have he := hconst b hu.1 hn x hx'.1 y hy'.1
          rw [hx'.2,hy'.2] at he
          norm_num at he
        have hsub (u : List ℕ) (v : ℕ) (hs : ∀ x∈u,x∈s)
            (hv : ∀ x∈u,b/2^x%2=v) :
            invariant orig (removeBit avail b) u := by
          intro j hj hja x hx y hy
          by_cases h : j=b
          · subst j
            exact (hv x hx).trans (hv y hy).symm
          · have hn : j∉avail := by
              intro hm
              exact hja (by simp [removeBit,hm,h])
            exact hconst j hj hn x (hs x hx) y (hs y hy)
        have hleft : invariant orig (removeBit avail b) (leftCell s b) :=
          hsub _ 0 (fun x hx => (List.mem_filter.mp hx).1)
            (fun x hx => by simpa [leftCell] using (List.mem_filter.mp hx).2)
        have hright : invariant orig (removeBit avail b) (rightCell s b) :=
          hsub _ 1 (fun x hx => (List.mem_filter.mp hx).1)
            (fun x hx => by simpa [rightCell] using (List.mem_filter.mp hx).2)
        have L := ihl (removeBit avail b) (leftCell s b) hu.2.1 hleft
        have R := ihr (removeBit avail b) (rightCell s b) hu.2.2 hright
        have hn := remove_length_lt avail b hb
        cases hlen : avail.length with
        | zero => omega
        | succ m =>
          have hm : (removeBit avail b).length ≤ m := by omega
          simp only [normalized,if_neg hL,if_neg hR,hlen,legalTree]
          exact ⟨hb,hL,hR,legal_depth_mono _ _ _ _ _ hm L,
            legal_depth_mono _ _ _ _ _ hm R⟩

theorem two_mask_normalization (a b : Fin 16) (t : QueryTree)
    (h : usesOnly [a.val,b.val] t) :
    ∃ u,legalTree 2 scenes (RC141.canonicalInventory a b) u ∧
      partitionOf t=partitionOf u := by
  have hc : invariant [a.val,b.val] [a.val,b.val] scenes := by
    intro q hq hn
    exact (hn hq).elim
  have hlegal := normalized_legal [a.val,b.val] [a.val,b.val] scenes t h hc
  change legalTree 2 scenes [a.val,b.val] (normalized t scenes) at hlegal
  obtain ⟨_,u,hu,he⟩ := RC141.raw_partition_covered a b (normalized t scenes) hlegal
  refine ⟨u,mem_legal_tree _ _ _ _ hu,?_⟩
  rw [← normalized_partition t,he]

end RC150
