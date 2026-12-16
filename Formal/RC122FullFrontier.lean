import Formal.RC118Parametric
import Formal.RC119Frontier

set_option autoImplicit false
open scoped BigOperators
namespace RC122
open RC102 RC109 RC118Param

-- All costs and TV below are divided by the common mass q.
-- Scene masses are (r,1,1,2), r=(1-4q)/q. Budget is B_actual/q.
def tvCheck (a : QueryTree) : Bool :=
  decide ((tvNum a=0 ∨ tvNum a=2 ∨ tvNum a=4) ∧
    (tvNum a=0 → partitionOf a=[[0,1,2,3]] ∨ partitionOf a=[[0],[1,2,3]]))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tv_catalogue (inv : List ℕ) (hi : inv ∈ inventories) :
    (trees 2 scenes inv).all tvCheck=true := by
  simp only [inventories,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst inv <;> decide

theorem tv_cases (inv : List ℕ) (a : QueryTree) (hi : inv ∈ inventories)
    (ha : legalTree 2 scenes inv a) :
    (tvNum a=0 ∨ tvNum a=2 ∨ tvNum a=4) ∧
      (tvNum a=0 → partitionOf a=[[0,1,2,3]] ∨ partitionOf a=[[0],[1,2,3]]) :=
  of_decide_eq_true (all_true_of_mem (trees 2 scenes inv) _ a
    (legal_tree_mem _ _ _ _ ha) (tv_catalogue inv hi))

theorem zero_tv_third (r d g : ℝ) (a : QueryTree)
    (hr : 1 ≤ r) (hd : 0 ≤ d) (hd' : d ≤ 1/6)
    (hg1 : g+d ≤ 1/3+2*d) (hg2 : g+d ≤ 2/3-2*d)
    (h : partitionOf a=[[0,1,2,3]] ∨ partitionOf a=[[0],[1,2,3]]) :
    g+d ≤ realReg r d 5 a := by
  have hm : 0 ≤ r*(2/3+d) := mul_nonneg (by linarith) (by linarith)
  rcases h with hp|hp <;> rw [realReg,hp] <;>
    norm_num [realCell,pos,neg,min_def] <;> split_ifs <;> nlinarith

theorem upper_price_bounds (r d g : ℝ) (inv : List ℕ) (a : QueryTree)
    (hi : inv ∈ inventories) (ha : legalTree 2 scenes inv a)
    (hr : 1 ≤ r) (hd : 0 ≤ d) (hd' : d ≤ 1/6) (hg : 1/6 ≤ g)
    (hg1 : g+d ≤ 1/3+2*d) (hg2 : g+d ≤ 2/3-2*d) :
    (0 ≤ realReg r d 1 a) ∧
    ((tvNum a:ℝ)+12*realReg r d 3 a ≥ 2) ∧
    (g*(tvNum a:ℝ)+2*realReg r d 3 a ≥ 1/3) ∧
    ((tvNum a:ℝ)+12*realReg r d 5 a ≥ 2+12*d) ∧
    (g*(tvNum a:ℝ)+2*realReg r d 5 a ≥ 2*(g+d)) := by
  have h1 := realReg_lower r d 1 inv a hi ha hr hd hd' (by simp)
  have h2 := realReg_lower r d 3 inv a hi ha hr hd hd' (by simp)
  have h3 := realReg_lower r d 5 inv a hi ha hr hd hd' (by simp)
  norm_num [scale] at h1 h2 h3
  have hv : 0 ≤ (tvNum a:ℝ) := by positivity
  have hreg1 : 0 ≤ realReg r d 1 a := le_trans (by positivity) h1
  have hreg3 : 0 ≤ realReg r d 5 a := le_trans (by positivity) h3
  have h2n : (2:ℝ) ≤ (tvNum a:ℝ)+2*(regNum 3 a:ℝ) := by
    exact_mod_cast (per_price_bounds inv a hi ha).1
  have hmid : 2 ≤ (tvNum a:ℝ)+12*realReg r d 3 a := by linarith
  have hmid2 : 1/3 ≤ g*(tvNum a:ℝ)+2*realReg r d 3 a := by
    have hh := mul_nonneg (sub_nonneg.mpr hg) hv
    nlinarith only [hmid,hh]
  refine ⟨hreg1,hmid,hmid2,?_,?_⟩
  all_goals
    obtain ⟨hc,hz⟩ := tv_cases inv a hi ha
    rcases hc with h0|h2v|h4
    · have h := zero_tv_third r d g a hr hd hd' hg1 hg2 (hz h0)
      rw [h0]
      push_cast
      nlinarith
    · have h := affine_bound r d 5 4 inv a hi ha hr hd hd' (by simp)
        (per_price_bounds inv a hi ha).2.1
      rw [h2v] at h ⊢
      push_cast at h ⊢
      nlinarith
    · rw [h4]
      push_cast
      nlinarith

abbrev Policy := QueryTree × QueryTree × QueryTree
def legal (inv : List ℕ) (P : Policy) : Prop :=
  legalTree 2 scenes inv P.1 ∧ legalTree 2 scenes inv P.2.1 ∧ legalTree 2 scenes inv P.2.2
noncomputable def cost (r d w1 w2 w3 : ℝ) (P : Policy) : ℝ :=
  weightedR r d w1 w2 w3 P.1 P.2.1 P.2.2
noncomputable def info (w1 w2 w3 : ℝ) (P : Policy) : ℝ :=
  weightedV w1 w2 w3 P.1 P.2.1 P.2.2

theorem policy_supports (r d g w1 w2 w3 : ℝ) (inv : List ℕ) (P : Policy)
    (hi : inv∈inventories) (hP : legal inv P) (hr : 1 ≤ r) (hd : 0 ≤ d)
    (hd' : d ≤ 1/6) (hg : 1/6 ≤ g) (hg1 : g+d ≤ 1/3+2*d) (hg2 : g+d ≤ 2/3-2*d)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) :
    0 ≤ info w1 w2 w3 P ∧
    2*w2+w3*(2+12*d) ≤ info w1 w2 w3 P+12*cost r d w1 w2 w3 P ∧
    w2/3+2*w3*(g+d) ≤ g*info w1 w2 w3 P+2*cost r d w1 w2 w3 P := by
  have a := upper_price_bounds r d g inv P.1 hi hP.1 hr hd hd' hg hg1 hg2
  have b := upper_price_bounds r d g inv P.2.1 hi hP.2.1 hr hd hd' hg hg1 hg2
  have c := upper_price_bounds r d g inv P.2.2 hi hP.2.2 hr hd hd' hg hg1 hg2
  have ha : 0 ≤ (tvNum P.1:ℝ) := by positivity
  have hb : 0 ≤ (tvNum P.2.1:ℝ) := by positivity
  have hc : 0 ≤ (tvNum P.2.2:ℝ) := by positivity
  have hg0 : 0 ≤ g := by linarith
  have a1 := mul_nonneg hw1 ha
  have a2 := mul_nonneg hw1 a.1
  have a3 := mul_nonneg hg0 a1
  have b1 := mul_le_mul_of_nonneg_left b.2.1 hw2
  have b2 := mul_le_mul_of_nonneg_left b.2.2.1 hw2
  have c1 := mul_le_mul_of_nonneg_left c.2.2.2.1 hw3
  have c2 := mul_le_mul_of_nonneg_left c.2.2.2.2 hw3
  unfold cost info weightedR weightedV
  refine ⟨?_,?_,?_⟩
  · positivity
  · nlinarith only [a1,a2,b1,c1]
  · nlinarith only [a2,a3,b2,c2]

theorem average_affine {I : Type*} [Fintype I] (w r v : I → ℝ) (k A B : ℝ)
    (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i=1) (h : ∀ i,k ≤ A*v i+B*r i) :
    k ≤ A*(∑ i,w i*v i)+B*(∑ i,w i*r i) := by
  calc
    k = ∑ i,w i*k := by rw [← Finset.sum_mul,hs,one_mul]
    _ ≤ ∑ i,w i*(A*v i+B*r i) := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
    _ = ∑ i,(A*(w i*v i)+B*(w i*r i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]

def Feasible (r d w1 w2 w3 B V : ℝ) : Prop :=
  ∃ inv∈inventories, ∃ n : ℕ, ∃ (P : Fin n → Policy) (w : Fin n → ℝ),
    (∀ i,0 ≤ w i) ∧ (∑ i,w i=1) ∧ (∀ i,legal inv (P i)) ∧
    (∑ i,w i*cost r d w1 w2 w3 (P i)) ≤ B ∧
    (∑ i,w i*info w1 w2 w3 (P i))=V

noncomputable def frontier (d g w1 w2 w3 B : ℝ) : ℝ :=
  if B<w3*d then 2*(w1+w2+2*w3)-2*B/d
  else max 0 (max (2*(w2+w3)-12*(B-w3*d)) (2*w3-2*(B-(w3*d+w2/6))/g))

theorem full_lower (r d g w1 w2 w3 B V : ℝ)
    (hr : 1 ≤ r) (hd : 0<d) (hd' : d ≤ 1/6) (hg : 1/6 ≤ g)
    (hg1 : g+d ≤ 1/3+2*d) (hg2 : g+d ≤ 2/3-2*d)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hw13 : w3*d ≤ w1/6) (hw23 : w3*d ≤ w2/6) (h : Feasible r d w1 w2 w3 B V) :
    frontier d g w1 w2 w3 B ≤ V := by
  obtain ⟨inv,hi,n,P,w,hw,hs,hP,hR,hV⟩ := h
  let R : Fin n→ℝ := fun i => cost r d w1 w2 w3 (P i)
  let W : Fin n→ℝ := fun i => info w1 w2 w3 (P i)
  change (∑ i,w i*R i) ≤ B at hR
  change (∑ i,w i*W i)=V at hV
  have hsup (i : Fin n) := policy_supports r d g w1 w2 w3 inv (P i) hi (hP i)
    hr (le_of_lt hd) hd' hg hg1 hg2 hw1 hw2 hw3
  have hpos : 0 ≤ V := by
    rw [← hV]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hsup i).1)
  have hg0 : 0<g := by linarith
  by_cases hB : B<w3*d
  · have hinj : injectiveInventory inv=true := by
      cases he : injectiveInventory inv with
      | true => rfl
      | false =>
        have hmin (i : Fin n) : w3*d ≤ 0*W i+1*R i := by
          have hh := family_entry_cost r d w1 w2 w3 inv (P i).1 (P i).2.1 (P i).2.2
            hi (hP i).1 (hP i).2.1 (hP i).2.2 hr (le_of_lt hd) hd' hw1 hw2 hw3 hw13 hw23 he
          simpa [R,cost] using hh
        have hh := average_affine w R W (w3*d) 0 1 hw hs hmin
        norm_num at hh
        exfalso
        linarith
    have hlow (i : Fin n) : 2*d*(w1+w2+2*w3) ≤ d*W i+2*R i :=
      (family_affine_bounds r d w1 w2 w3 inv (P i).1 (P i).2.1 (P i).2.2
        hi (hP i).1 (hP i).2.1 (hP i).2.2 hr (le_of_lt hd) hd' hw1 hw2 hw3).2 hinj
    have hh := average_affine w R W _ d 2 hw hs hlow
    rw [hV] at hh
    simp only [frontier,if_pos hB]
    apply (mul_le_mul_right hd).mp
    have he : (2*(w1+w2+2*w3)-2*B/d)*d=2*d*(w1+w2+2*w3)-2*B := by
      field_simp [ne_of_gt hd] <;> ring
    rw [he]
    nlinarith only [hh,hR]
  · have hm (i : Fin n) : 2*w2+w3*(2+12*d) ≤ 1*W i+12*R i := by
      simpa [W,R] using (hsup i).2.1
    have hl (i : Fin n) : w2/3+2*w3*(g+d) ≤ g*W i+2*R i := (hsup i).2.2
    have Hm := average_affine w R W _ 1 12 hw hs hm
    have Hl := average_affine w R W _ g 2 hw hs hl
    rw [hV] at Hm Hl
    simp only [frontier,if_neg hB]
    have H := RC119.upper_supports 1 w2 w3 d g (∑ i,w i*R i) V B hg0 hR hpos
      (by simpa using Hm) (by simpa using Hl)
    simpa using H

-- The five actual endpoint policies, not arbitrary assumed cost/TV points.
def A0 : Policy := (a0,b0,c0)
def A1 : Policy := (a0,b0,b0)
def C0 : Policy := (a1,b1,b1)
def C1 : Policy := (a1,a1,b1)
def C2 : Policy := (a1,a1,a1)

theorem legal_endpoints : legal [6,12] A0 ∧ legal [6,12] A1 ∧
    legal [2,14] C0 ∧ legal [2,14] C1 ∧ legal [2,14] C2 := by
  have h := witness_A_zero
  have k := witness_B_entry
  exact ⟨⟨h.1,h.2.1,h.2.2.1⟩,⟨h.1,h.2.1,h.2.1⟩,
    ⟨k.1,k.2.1,k.2.2.1⟩,⟨k.1,k.1,k.2.1⟩,⟨k.1,k.1,k.1⟩⟩

theorem endpoint_parts :
    partitionOf a0=[[0],[1],[2,3]] ∧ partitionOf b0=[[0,1],[2,3]] ∧
    partitionOf c0=[[0],[1],[2],[3]] ∧ partitionOf a1=[[0],[1,2,3]] ∧
    partitionOf b1=[[0],[1],[2,3]] := by decide

set_option maxHeartbeats 0 in
theorem endpoint_regrets (r d g : ℝ) (hr : 1 ≤ r) (hd : 0 ≤ d) (hd' : d ≤ 1/6)
    (hg : g+d=min (1/3+2*d) (2/3-2*d)) :
    realReg r d 1 a0=0 ∧ realReg r d 3 b0=0 ∧ realReg r d 5 c0=0 ∧
    realReg r d 5 b0=d ∧ realReg r d 1 a1=0 ∧ realReg r d 3 b1=0 ∧
    realReg r d 5 b1=d ∧ realReg r d 3 a1=1/6 ∧ realReg r d 5 a1=g+d := by
  obtain ⟨ha,hb,hc,he,hf⟩ := endpoint_parts
  have hp : 0 ≤ r*(2/3+d) := mul_nonneg (by linarith) (by linarith)
  have hr6 : 0 ≤ r/6 := by linarith
  have hr2 : 0 ≤ r/2 := by linarith
  have hr21 : 0 ≤ r/2+1/6 := by linarith
  have hd1 : 0 ≤ 1/3+d := by linarith
  have hp1 : 0 ≤ r*(2/3+d)+(1/3+d) := add_nonneg hp hd1
  have hd2 : 0 ≤ 2/3-2*d := by linarith
  have hmin : min (2/3-2*d) d=d := min_eq_right (by linarith)
  have hlast : min (2/3-2*d) (1/3+d+d)=g+d := by
    rw [hg,min_comm (2/3-2*d),show (1/3+d+d:ℝ)=1/3+2*d by ring]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [realReg,ha,hb,hc,he,hf] <;>
    norm_num [realCell,pos,neg,min_eq_left hr6,min_eq_left hr2,
      min_eq_left hr21,min_eq_left hp,min_eq_left hp1,min_eq_left hd1,
      min_eq_left hd,min_eq_right hd2,hmin,hlast]
  all_goals
    first
    | (rw [hg]; simp only [min_def]; split_ifs <;> nlinarith [hp])
    | (simp only [min_def]; split_ifs <;> nlinarith [hp])
    | nlinarith [hp]

theorem endpoint_values (r d g w1 w2 w3 : ℝ)
    (hr : 1 ≤ r) (hd : 0 ≤ d) (hd' : d ≤ 1/6) (hg : g+d=min (1/3+2*d) (2/3-2*d)) :
    (cost r d w1 w2 w3 A0=0 ∧ info w1 w2 w3 A0=2*(w1+w2+2*w3)) ∧
    (cost r d w1 w2 w3 A1=w3*d ∧ info w1 w2 w3 A1=2*(w1+w2+w3)) ∧
    (cost r d w1 w2 w3 C0=w3*d ∧ info w1 w2 w3 C0=2*(w2+w3)) ∧
    (cost r d w1 w2 w3 C1=w3*d+w2/6 ∧ info w1 w2 w3 C1=2*w3) ∧
    (cost r d w1 w2 w3 C2=w3*d+w2/6+w3*g ∧ info w1 w2 w3 C2=0) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := endpoint_regrets r d g hr hd hd' hg
  have v0 : tvNum a0=2 := by decide
  have v1 : tvNum b0=2 := by decide
  have v2 : tvNum c0=4 := by decide
  have v3 : tvNum a1=0 := by decide
  have v4 : tvNum b1=2 := by decide
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    simp only [cost,info,A0,A1,C0,C1,C2,weightedR,weightedV,
      h1,h2,h3,h4,h5,h6,h7,h8,h9,v0,v1,v2,v3,v4] <;> push_cast <;> ring

theorem feasible_mix (r d w1 w2 w3 B V θ : ℝ) (inv : List ℕ) (P Q : Policy)
    (hi : inv ∈ inventories) (hp : legal inv P) (hq : legal inv Q)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hR : (1-θ)*cost r d w1 w2 w3 P+θ*cost r d w1 w2 w3 Q ≤ B)
    (hV : (1-θ)*info w1 w2 w3 P+θ*info w1 w2 w3 Q=V) :
    Feasible r d w1 w2 w3 B V := by
  refine ⟨inv,hi,2,fun i => if i=0 then P else Q,fun i => if i=0 then 1-θ else θ,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_two]
  · intro i
    fin_cases i <;> simp [hp,hq]
  · simpa [Fin.sum_univ_two] using hR
  · simpa [Fin.sum_univ_two] using hV

theorem frontier_attained (r d g w1 w2 w3 B : ℝ)
    (hr : 1 ≤ r) (hd : 0<d) (hd' : d ≤ 1/6) (hg : 1/6 ≤ g)
    (hge : g+d=min (1/3+2*d) (2/3-2*d))
    (hw2 : 0<w2) (hw3 : 0<w3) (hB : 0 ≤ B) :
    Feasible r d w1 w2 w3 B (frontier d g w1 w2 w3 B) := by
  have hg0 : 0<g := by linarith
  have h0 : 0<w3*d := mul_pos hw3 hd
  have h23 : 0<w3*g := mul_pos hw3 hg0
  obtain ⟨lA,lA',lC,lC',lC''⟩ := legal_endpoints
  obtain ⟨⟨rA,vA⟩,⟨rA',vA'⟩,⟨rC,vC⟩,⟨rC',vC'⟩,⟨rC'',vC''⟩⟩ :=
    endpoint_values r d g w1 w2 w3 hr (le_of_lt hd) hd' hge
  by_cases h : B<w3*d
  · simp only [frontier,if_pos h]
    let θ := B/(w3*d)
    have ht : 0 ≤ θ := div_nonneg hB (le_of_lt h0)
    have ht' : θ ≤ 1 := (div_le_iff₀ h0).2 (by linarith)
    apply feasible_mix r d w1 w2 w3 B _ θ [6,12] A0 A1 (by decide) lA lA' ht ht'
    · rw [rA,rA']
      dsimp [θ]
      have he : (B/(w3*d))*(w3*d)=B := by field_simp [ne_of_gt h0]
      nlinarith only [he]
    · rw [vA,vA']
      dsimp [θ]
      field_simp [ne_of_gt hd,ne_of_gt hw3] <;> ring
  · simp only [frontier,if_neg h]
    have hlow : w3*d ≤ B := le_of_not_gt h
    have hor := RC119.upper_line_order 1 w2 w3 d g B hg0 hg
    dsimp at hor
    by_cases hmid : B ≤ w3*d+w2/6
    · have hm : 0 ≤ 2*(w2+w3)-12*(B-w3*d) := by linarith
      have hh : 2*w3-2*(B-(w3*d+w2/6))/g ≤ 2*(w2+w3)-12*(B-w3*d) := by
        simpa using hor.1 (by simpa using hmid)
      rw [max_eq_left hh,max_eq_right hm]
      let θ := (B-w3*d)/(w2/6)
      have hden : 0<w2/6 := by positivity
      have ht : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlow) (le_of_lt hden)
      have ht' : θ ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
      apply feasible_mix r d w1 w2 w3 B _ θ [2,14] C0 C1 (by decide) lC lC' ht ht'
      · rw [rC,rC']
        dsimp [θ]
        have he : (B-w3*d)/(w2/6)*(w2/6)=B-w3*d := by field_simp [ne_of_gt hden]
        nlinarith only [he]
      · rw [vC,vC']
        dsimp [θ]
        field_simp [ne_of_gt hw2] <;> ring
    · have hmid' : w3*d+w2/6 ≤ B := le_of_not_ge hmid
      have hh : 2*(w2+w3)-12*(B-w3*d) ≤ 2*w3-2*(B-(w3*d+w2/6))/g := by
        simpa using hor.2 (by simpa using hmid')
      rw [max_eq_right hh]
      by_cases hend : B ≤ w3*d+w2/6+w3*g
      · have hv : 0 ≤ 2*w3-2*(B-(w3*d+w2/6))/g := by
          apply (mul_le_mul_right hg0).mp
          have he : (2*w3-2*(B-(w3*d+w2/6))/g)*g=2*w3*g-2*(B-(w3*d+w2/6)) := by
            field_simp [ne_of_gt hg0] <;> ring
          rw [he]
          nlinarith only [hend]
        rw [max_eq_right hv]
        let θ := (B-(w3*d+w2/6))/(w3*g)
        have ht : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hmid') (le_of_lt h23)
        have ht' : θ ≤ 1 := (div_le_iff₀ h23).2 (by linarith)
        apply feasible_mix r d w1 w2 w3 B _ θ [2,14] C1 C2 (by decide) lC' lC'' ht ht'
        · rw [rC',rC'']
          dsimp [θ]
          have he : (B-(w3*d+w2/6))/(w3*g)*(w3*g)=B-(w3*d+w2/6) := by
            field_simp [ne_of_gt h23] <;> ring
          nlinarith only [he]
        · rw [vC',vC'']
          dsimp [θ]
          field_simp [ne_of_gt hw3,ne_of_gt hg0] <;> ring
      · have hneg : 2*w3-2*(B-(w3*d+w2/6))/g ≤ 0 := by
          apply (mul_le_mul_right hg0).mp
          have he : (2*w3-2*(B-(w3*d+w2/6))/g)*g=2*w3*g-2*(B-(w3*d+w2/6)) := by
            field_simp [ne_of_gt hg0] <;> ring
          rw [he]
          nlinarith only [le_of_not_ge hend]
        rw [max_eq_left hneg]
        apply feasible_mix r d w1 w2 w3 B 0 0 [2,14] C2 C2 (by decide) lC'' lC''
          (by norm_num) (by norm_num)
        · rw [rC'']
          norm_num
          linarith
        · rw [vC'']
          norm_num

-- End-to-end statement for the real-parameter normalized finite-tree model.
-- Full trace/seed reduction and scaling by q are separate analytic arguments.
theorem exact_full_frontier (r d g w1 w2 w3 B : ℝ)
    (hr : 1 ≤ r) (hd : 0<d) (hd' : d ≤ 1/6) (hg : 1/6 ≤ g)
    (hge : g+d=min (1/3+2*d) (2/3-2*d))
    (hw1 : 0<w1) (hw2 : 0<w2) (hw3 : 0<w3)
    (hw13 : w3*d ≤ w1/6) (hw23 : w3*d ≤ w2/6) (hB : 0 ≤ B) :
    IsLeast {V : ℝ | Feasible r d w1 w2 w3 B V} (frontier d g w1 w2 w3 B) := by
  have hg1 : g+d ≤ 1/3+2*d := by rw [hge]; exact min_le_left _ _
  have hg2 : g+d ≤ 2/3-2*d := by rw [hge]; exact min_le_right _ _
  exact ⟨frontier_attained r d g w1 w2 w3 B hr hd hd' hg hge hw2 hw3 hB,
    fun V h => full_lower r d g w1 w2 w3 B V hr hd hd' hg hg1 hg2
      (le_of_lt hw1) (le_of_lt hw2) (le_of_lt hw3) hw13 hw23 h⟩

end RC122
