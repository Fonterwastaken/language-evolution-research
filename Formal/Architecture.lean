import Formal.Extremality
import Formal.ReviewClosure

set_option autoImplicit false
namespace RC107Architecture
open RC102

-- All wrong-architecture policies lie above the exact affine frontiers.
def marginCheck (inv : List ℕ) (s : PhaseStats) : Bool := decide (
  ((injectiveInventory inv = false ∨ cutInventory inv = true) → 1 ≤ s.regret) ∧
  ((cutInventory inv = false ∧ s.regret = 1) → 2 ≤ s.paid))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_margins (inv : List ℕ) (hi : inv ∈ inventories) :
    (rowsFor inv).all (marginCheck inv) = true := by
  simp only [inventories,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst inv <;> decide

theorem wrong_low_lower (g : ℝ) (hg : 0 ≤ g) (inv : List ℕ) (s : PhaseStats)
    (hs : validStats inv s) (hw : injectiveInventory inv = false ∨ cutInventory inv = true) :
    1/72 ≤ phaseCost g s := by
  have h := all_true_of_mem (rowsFor inv) (marginCheck inv) s hs.2 (all_margins inv hs.1)
  unfold marginCheck at h
  have hp := of_decide_eq_true h
  have hr : (1:ℝ) ≤ s.regret := by exact_mod_cast hp.1 hw
  have hh : 0 ≤ g*(s.paid : ℝ) := mul_nonneg hg (by positivity)
  unfold phaseCost
  nlinarith only [hr,hh]

theorem wrong_high_lower (g : ℝ) (hg : 0 ≤ g) (inv : List ℕ) (s : PhaseStats)
    (hs : validStats inv s) (hw : cutInventory inv = false) :
    min (g/3) (1/36) ≤ phaseCost g s := by
  have h := all_true_of_mem (rowsFor inv) (marginCheck inv) s hs.2 (all_margins inv hs.1)
  unfold marginCheck at h
  have hp := of_decide_eq_true h
  by_cases hr : s.regret=0
  · have hh := (finite_phase_property inv s hs).1 hr
    have hcast : (4:ℝ) ≤ s.paid := by exact_mod_cast hh
    have hmul := mul_nonneg hg (sub_nonneg.mpr hcast)
    apply le_trans (min_le_left _ _)
    simp [phaseCost,hr]
    nlinarith only [hmul]
  · by_cases hr' : s.regret=1
    · have hh := hp.2 ⟨hw,hr'⟩
      have hcast : (2:ℝ) ≤ s.paid := by exact_mod_cast hh
      have hmul := mul_nonneg hg (sub_nonneg.mpr hcast)
      have ha := min_le_left (g/3) (1/36:ℝ)
      have hb := min_le_right (g/3) (1/36:ℝ)
      have hmid : min (g/3) (1/36:ℝ) ≤ 1/72+g/6 := by linarith only [ha,hb]
      apply le_trans hmid
      unfold phaseCost
      rw [hr']
      norm_num
      nlinarith only [hmul]
    · have hh : 2 ≤ s.regret := by omega
      have hcast : (2:ℝ) ≤ s.regret := by exact_mod_cast hh
      have hmul : 0 ≤ g*(s.paid:ℝ) := mul_nonneg hg (by positivity)
      apply le_trans (min_le_right _ _)
      unfold phaseCost
      nlinarith only [hcast,hmul]

theorem wrong_high_witnesses : validStats [6,12] ⟨0,4,8⟩ ∧ validStats [6,12] ⟨2,0,6⟩ ∧ cutInventory [6,12] = false := by
  exact ⟨low_witness,⟨by decide,by decide⟩,by decide⟩

theorem architecture_low_stable (g ε : ℝ) (hg : 0 < g) (hgap : 2*ε < 1/72-g/3)
    (inv : List ℕ) (s : PhaseStats) (hs : validStats inv s)
    (hw : injectiveInventory inv = false ∨ cutInventory inv = true) (good' bad' : ℝ)
    (hgood : |good'-g/3| ≤ ε) (hbad : |bad'-phaseCost g s| ≤ ε) : good' < bad' := by
  have hh := wrong_low_lower g (le_of_lt hg) inv s hs hw
  exact RC104.strict_gap_stability _ _ _ _ _ hgood hbad (by linarith)

theorem architecture_high_stable (g ε : ℝ) (hg : 1/24 < g) (hgap : 2*ε < min (g/3-1/72) (1/72))
    (inv : List ℕ) (s : PhaseStats) (hs : validStats inv s) (hw : cutInventory inv = false)
    (good' bad' : ℝ) (hgood : |good'-1/72| ≤ ε) (hbad : |bad'-phaseCost g s| ≤ ε) : good' < bad' := by
  have hh := wrong_high_lower g (by linarith) inv s hs hw
  have ha := lt_of_lt_of_le hgap (min_le_left _ _)
  have hb := lt_of_lt_of_le hgap (min_le_right _ _)
  have hc : 2*ε+1/72 < min (g/3) (1/36:ℝ) := lt_min (by linarith) (by linarith)
  exact RC104.strict_gap_stability _ _ _ _ _ hgood hbad (by linarith)

end RC107Architecture
