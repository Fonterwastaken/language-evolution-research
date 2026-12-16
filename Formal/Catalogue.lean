import Formal.Extremality
import Formal.ReviewClosure

set_option autoImplicit false
open scoped BigOperators
namespace RC107Catalogue
open RC102 RC105

def ratios : Counts := [(0,1),(1,3),(1,2),(2,3),(1,1)]
def canon (rs : Counts) : Counts := ratios.map (fun r =>
  let t := rs.filter (fun uv => uv.1*r.2 == (uv.1+uv.2)*r.1)
  ((t.map Prod.fst).sum,(t.map Prod.snd).sum))
def nonconstantLabels : List (List ℕ) := [[0],[1],[0,1],[2],[0,2],[1,2],[0,1,2],[3],[0,3],[1,3],[0,1,3],[2,3],[0,2,3],[1,2,3]]
structure Certificate where
  src : Counts
  dst : Counts
  den : ℕ
  mat : List (List ℕ)

def certificates : List Certificate := [
  ⟨[(0,2),(1,2),(8,8),(0,0),(3,0)], [(0,1),(2,4),(6,6),(2,1),(2,0)], 24, [[12,12,0,0,0],[0,24,0,0,0],[0,3,18,3,0],[24,0,0,0,0],[0,0,0,8,16]]⟩,
  ⟨[(0,3),(1,2),(6,6),(2,1),(3,0)], [(0,2),(0,0),(10,10),(0,0),(2,0)], 3, [[2,0,1,0,0],[0,0,3,0,0],[0,0,3,0,0],[0,0,3,0,0],[0,0,1,0,2]]⟩,
  ⟨[(0,3),(1,2),(7,7),(0,0),(4,0)], [(0,1),(1,2),(9,9),(0,0),(2,0)], 6, [[2,0,4,0,0],[0,6,0,0,0],[0,0,6,0,0],[6,0,0,0,0],[0,0,3,0,3]]⟩,
  ⟨[(0,3),(3,6),(3,3),(0,0),(6,0)], [(0,1),(3,6),(5,5),(0,0),(4,0)], 3, [[1,0,2,0,0],[0,3,0,0,0],[0,0,3,0,0],[3,0,0,0,0],[0,0,1,0,2]]⟩,
  ⟨[(0,3),(0,0),(8,8),(2,1),(2,0)], [(0,2),(1,2),(6,6),(4,2),(1,0)], 24, [[16,8,0,0,0],[24,0,0,0,0],[0,3,18,3,0],[0,0,0,24,0],[0,0,0,12,12]]⟩,
  ⟨[(0,4),(2,4),(2,2),(4,2),(4,0)], [(0,3),(1,2),(6,6),(2,1),(3,0)], 8, [[6,0,1,1,0],[0,4,4,0,0],[0,0,8,0,0],[0,0,6,2,0],[0,0,0,2,6]]⟩,
  ⟨[(0,4),(0,0),(7,7),(2,1),(3,0)], [(0,2),(0,0),(9,9),(2,1),(1,0)], 12, [[6,0,3,3,0],[12,0,0,0,0],[0,0,12,0,0],[0,0,12,0,0],[0,0,0,8,4]]⟩,
  ⟨[(0,5),(1,2),(4,4),(2,1),(5,0)], [(0,4),(2,4),(2,2),(4,2),(4,0)], 20, [[16,4,0,0,0],[0,20,0,0,0],[0,5,10,5,0],[0,0,0,20,0],[0,0,0,4,16]]⟩,
  ⟨[(0,5),(2,4),(2,2),(2,1),(6,0)], [(0,4),(1,2),(6,6),(0,0),(5,0)], 30, [[24,0,6,0,0],[0,15,15,0,0],[0,0,30,0,0],[0,0,30,0,0],[0,0,5,0,25]]⟩,
  ⟨[(0,6),(1,2),(2,2),(4,2),(5,0)], [(0,5),(0,0),(6,6),(2,1),(4,0)], 60, [[50,0,5,5,0],[0,0,60,0,0],[0,0,60,0,0],[0,0,45,15,0],[0,0,0,12,48]]⟩,
  ⟨[(0,6),(0,0),(3,3),(6,3),(3,0)], [(0,4),(0,0),(5,5),(6,3),(1,0)], 6, [[4,0,1,1,0],[6,0,0,0,0],[0,0,6,0,0],[0,0,2,4,0],[0,0,0,4,2]]⟩,
  ⟨[(0,6),(0,0),(6,6),(0,0),(6,0)], [(0,5),(1,2),(4,4),(2,1),(5,0)], 6, [[5,1,0,0,0],[6,0,0,0,0],[0,1,4,1,0],[6,0,0,0,0],[0,0,0,1,5]]⟩,
  ⟨[(0,7),(2,4),(0,0),(2,1),(8,0)], [(0,6),(1,2),(4,4),(0,0),(7,0)], 56, [[48,0,8,0,0],[0,28,28,0,0],[56,0,0,0,0],[0,0,56,0,0],[0,0,7,0,49]]⟩,
  ⟨[(0,8),(1,2),(0,0),(4,2),(7,0)], [(0,7),(0,0),(4,4),(2,1),(6,0)], 112, [[98,0,7,7,0],[0,0,112,0,0],[112,0,0,0,0],[0,0,84,28,0],[0,0,0,16,96]]⟩
]

def matAt (c : Certificate) (i j : ℕ) : ℕ := (((c.mat[i]?).getD [])[j]?).getD 0
def rowAt (r : Counts) (i : ℕ) : ℕ × ℕ := r[i]?.getD (0,0)
def idx : List ℕ := [0,1,2,3,4]
def checkCert (c : Certificate) : Bool :=
  (decide (0 < c.den) && idx.all (fun i => (idx.map (matAt c i)).sum == c.den)) &&
  idx.all (fun j =>
    ((idx.map (fun i => (rowAt c.src i).1 * matAt c i j)).sum == c.den * (rowAt c.dst j).1) &&
    ((idx.map (fun i => (rowAt c.src i).2 * matAt c i j)).sum == c.den * (rowAt c.dst j).2))

theorem all_certificates_valid : certificates.all checkCert = true := by decide

noncomputable def matrix (c : Certificate) (i j : Fin 5) : ℝ := (matAt c i.val j.val : ℝ)/c.den
noncomputable def likelihood (r : Counts) (h : Bool) (i : Fin 5) : ℝ :=
  ((if h then (rowAt r i.val).1 else (rowAt r i.val).2 : ℕ) : ℝ)/12

theorem certificate_garbling (c : Certificate) (hc : c ∈ certificates) :
    (∀ i j, 0 ≤ matrix c i j) ∧ (∀ i, ∑ j, matrix c i j = 1) ∧
    (∀ h j, ∑ i, likelihood c.src h i * matrix c i j = likelihood c.dst h j) := by
  have hv := all_true_of_mem certificates checkCert c hc all_certificates_valid
  unfold checkCert at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have hd : (0:ℝ) < c.den := by exact_mod_cast hv.1.1
  have hr : ∀ i ∈ idx, (idx.map (matAt c i)).sum = c.den := by
    intro i hi
    exact beq_iff_eq.mp (all_true_of_mem idx _ i hi hv.1.2)
  have he : ∀ j ∈ idx,
      (idx.map (fun i => (rowAt c.src i).1*matAt c i j)).sum = c.den*(rowAt c.dst j).1 ∧
      (idx.map (fun i => (rowAt c.src i).2*matAt c i j)).sum = c.den*(rowAt c.dst j).2 := by
    intro j hj
    have hh := all_true_of_mem idx _ j hj hv.2
    simp only [Bool.and_eq_true] at hh
    exact ⟨beq_iff_eq.mp hh.1,beq_iff_eq.mp hh.2⟩
  refine ⟨fun i j => div_nonneg (by positivity) (le_of_lt hd),?_,?_⟩
  · intro i
    have hi : i.val ∈ idx := by fin_cases i <;> decide
    have hh := hr i.val hi
    simp only [idx,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero] at hh
    have hs := congrArg (fun n : ℕ => (n:ℝ)) hh
    push_cast at hs
    simp [matrix,Fin.sum_univ_succ]
    field_simp [ne_of_gt hd] <;> linarith
  · intro h j
    have hj : j.val ∈ idx := by fin_cases j <;> decide
    have h1 := (he j.val hj).1
    have h2 := (he j.val hj).2
    simp only [idx,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero] at h1 h2
    have h1' := congrArg (fun n : ℕ => (n:ℝ)) h1
    have h2' := congrArg (fun n : ℕ => (n:ℝ)) h2
    push_cast at h1' h2'
    cases h <;> simp [likelihood,matrix,Fin.sum_univ_succ]
    · field_simp [ne_of_gt hd] <;> nlinarith only [h2']
    · field_simp [ne_of_gt hd] <;> nlinarith only [h1']

def comparable (u v : Counts) : Bool := u == v || certificates.any (fun c =>
  (u == c.src && v == c.dst) || (v == c.src && u == c.dst))
def labelCode (b : List ℕ) : ℕ := (b.map (fun x => 2^x)).sum
def checkPair (p q : Parts) (b d : List ℕ) : Bool :=
  if labelCode b < labelCode d ∧ labelSig p b = labelSig q b ∧ labelSig p d = labelSig q d then
    comparable (canon (counts p b d)) (canon (counts q b d)) else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_catalogue_comparable : catalogue.all (fun p => catalogue.all (fun q =>
    nonconstantLabels.all (fun b => nonconstantLabels.all (fun d => checkPair p q b d)))) = true := by decide

theorem comparable_garbling (u v : Counts) (h : comparable u v = true) :
    u = v ∨ ∃ c ∈ certificates, (u = c.src ∧ v = c.dst) ∨ (v = c.src ∧ u = c.dst) := by
  unfold comparable at h
  simp only [Bool.or_eq_true] at h
  rcases h with hh | hh
  · exact Or.inl (beq_iff_eq.mp hh)
  · right
    simp only [List.any_eq_true] at hh
    obtain ⟨c,hc,he⟩ := hh
    refine ⟨c,hc,?_⟩
    simpa only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] using he

theorem optimal_canonical_comparable (p q : Parts) (b d : List ℕ)
    (hp : p ∈ catalogue) (hq : q ∈ catalogue) (hb : b ∈ nonconstantLabels) (hd : d ∈ nonconstantLabels)
    (hm : labelCode b < labelCode d ∧ labelSig p b = labelSig q b ∧ labelSig p d = labelSig q d) :
    let u := canon (counts p b d)
    let v := canon (counts q b d)
    u = v ∨ ∃ c ∈ certificates, (u = c.src ∧ v = c.dst) ∨ (v = c.src ∧ u = c.dst) := by
  have h1 := all_true_of_mem catalogue _ p hp all_catalogue_comparable
  have h2 := all_true_of_mem catalogue _ q hq h1
  have h3 := all_true_of_mem nonconstantLabels _ b hb h2
  have h4 := all_true_of_mem nonconstantLabels _ d hd h3
  unfold checkPair at h4
  rw [if_pos hm] at h4
  exact comparable_garbling _ _ h4

end RC107Catalogue
