import Mathlib

set_option autoImplicit false
namespace RC102

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- Counts of equally likely scene/price trials conditional on each of two meanings.
-- Each row gives the two likelihood numerators for one observed (price, cell, label).
abbrev Counts := List (ℕ × ℕ)

def a : Counts := [(1,1),(0,0),(0,0),(1,1),(1,1),(1,1),(1,1),(1,1),
  (1,1),(1,1),(1,1),(0,0),(0,1),(2,1),(1,0),(0,1)]
def b : Counts := [(1,1),(0,0),(0,1),(2,1),(1,0),(0,1),(1,1),(1,1),
  (1,1),(1,1),(1,1),(1,1),(0,1),(1,0),(1,0),(0,1)]
def high : Counts := [(1,1),(0,0),(1,1),(2,2),(1,2),(2,1),(1,0),(0,1),
  (1,2),(2,1),(1,0),(0,1)]

-- Concrete price-conditional partitions of scenes, and the two balanced truth functions.
def PA : List (List (List ℕ)) := [[[0],[1],[2,3]],[[0,1],[2,3]],[[0],[1,2],[3]]]
def PB : List (List (List ℕ)) := [[[0],[1,2],[3]],[[0,1],[2,3]],[[0,1],[2],[3]]]
def PH : List (List (List ℕ)) := [[[0],[1,2,3]],[[0,1,2],[3]],[[0,1,2],[3]]]
def countLabel (cell lab : List ℕ) (truth : Bool) : ℕ :=
  (cell.filter (fun x => (lab.contains x) == truth)).length

def observedCounts (parts : List (List (List ℕ))) : Counts :=
  parts.flatMap (fun partition => partition.flatMap (fun cell =>
    [false,true].map (fun truth => (countLabel cell [1,2] truth, countLabel cell [1,3] truth))))

theorem counts_from_partitions : observedCounts PA = a ∧ observedCounts PB = b ∧ observedCounts PH = high := by decide

-- Posterior distribution represented by masses over the three possible categories 0, 1/2, 1.
-- The first coordinate counts trials with posterior 0, the second with posterior 1/2,
-- the third with posterior 1; each is divided by 12 in the actual experiment.
def posteriorMass (parts : List (List (List ℕ))) (lab : List ℕ) (num den : ℕ) : ℕ :=
  ((parts.flatten.filter (fun cell => countLabel cell lab true * den == num * cell.length)).map List.length).sum

theorem known_label_matching :
    (posteriorMass PA [1,2] 0 1 = 3 ∧ posteriorMass PA [1,2] 1 2 = 6 ∧ posteriorMass PA [1,2] 1 1 = 3) ∧
    (posteriorMass PB [1,2] 0 1 = 3 ∧ posteriorMass PB [1,2] 1 2 = 6 ∧ posteriorMass PB [1,2] 1 1 = 3) ∧
    (posteriorMass PA [1,3] 0 1 = 2 ∧ posteriorMass PA [1,3] 1 2 = 8 ∧ posteriorMass PA [1,3] 1 1 = 2) ∧
    (posteriorMass PB [1,3] 0 1 = 2 ∧ posteriorMass PB [1,3] 1 2 = 8 ∧ posteriorMass PB [1,3] 1 1 = 2) := by decide

def mapSuccess (rows : Counts) : ℚ := (rows.map (fun p => (max p.1 p.2 : ℚ) / 24)).sum

def returnSuccess (rows : Counts) : ℚ := (rows.map (fun p =>
  if p.1 + p.2 = 0 then 0 else ((p.1 : ℚ)^2 + (p.2 : ℚ)^2) / (24 * (p.1 + p.2 : ℚ)))).sum

theorem counts_normalized :
    (a.map Prod.fst).sum = 12 ∧ (a.map Prod.snd).sum = 12 ∧
    (b.map Prod.fst).sum = 12 ∧ (b.map Prod.snd).sum = 12 ∧
    (high.map Prod.fst).sum = 12 ∧ (high.map Prod.snd).sum = 12 := by decide

theorem semantic_values :
    mapSuccess a = 7/12 ∧ returnSuccess a = 41/72 ∧
    mapSuccess b = 2/3 ∧ returnSuccess b = 47/72 ∧
    mapSuccess high = 2/3 ∧ returnSuccess high = 11/18 := by
  norm_num [mapSuccess, returnSuccess, a, b, high, List.map, List.sum_cons, List.sum_nil, max_def]

theorem matched_utility_semantic_gap : mapSuccess a < mapSuccess b ∧ returnSuccess a < returnSuccess b := by
  obtain ⟨ha, ha', hb, hb', _, _⟩ := semantic_values
  rw [ha, ha', hb, hb']
  norm_num

theorem scene_semantic_rank_reversal :
    (1/2 : ℚ) < 2/3 ∧ mapSuccess a < mapSuccess high ∧ returnSuccess a < returnSuccess high := by
  obtain ⟨ha, ha', _, _, hh, hh'⟩ := semantic_values
  rw [ha, ha', hh, hh']
  norm_num

end RC102
