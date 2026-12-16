import Formal.RC115Quantifier

set_option autoImplicit false
open scoped BigOperators
namespace RC118
open RC109Info

noncomputable def pairH {X : Type*} (p : X → ℝ) (u v : X) (c : ℝ) (x : X) : ℝ :=
  c*(oneLabel u x-oneLabel v x)/p x

theorem pair_mass {X : Type*} (p : X → ℝ) (u v : X) (c : ℝ)
    (hp : ∀ x,0<p x) (x : X) :
    p x*pairH p u v c x=c*(oneLabel u x-oneLabel v x) := by
  unfold pairH
  field_simp [ne_of_gt (hp x)]

theorem pairH_bound {X : Type*} (p : X → ℝ) (u v : X) (c : ℝ)
    (hp : ∀ x,0<p x) (hc : 0≤c) (hu : c≤p u) (hv : c≤p v) (x : X) :
    |pairH p u v c x| ≤ 1 := by
  classical
  by_cases hxu : x=u
  · subst x
    by_cases huv : u=v
    · simp [pairH,huv]
    · simp [pairH,oneLabel,huv,abs_div,abs_of_nonneg hc,abs_of_pos (hp u)]
      exact (div_le_iff₀ (hp u)).2 (by simpa using hu)
  · by_cases hxv : x=v
    · subst x
      simp [pairH,oneLabel,hxu,abs_div,abs_of_nonneg hc,abs_of_pos (hp v)]
      exact (div_le_iff₀ (hp v)).2 (by simpa using hv)
    · simp [pairH,oneLabel,hxu,hxv]

theorem pairH_centered {X : Type*} [Fintype X] (p : X → ℝ) (u v : X) (c : ℝ)
    (hp : ∀ x,0<p x) : ∑ x,p x*pairH p u v c x=0 := by
  classical
  simp only [pair_mass p u v c hp,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum]
  have h (z : X) : ∑ x, oneLabel z x=1 := by simp [oneLabel]
  rw [h u,h v,sub_self]

theorem weighted_pair_tv {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (f : X → Y) (u v : X) (c : ℝ)
    (hp : ∀ x,0<p x) (hc : 0≤c) :
    RC103.labelledTV p (det f) (fun x => (1+pairH p u v c x)/2)
      (fun x => (1-pairH p u v c x)/2) =
      c*RC103.labelledTV (fun _ => 1) (det f) (oneLabel u) (oneLabel v) := by
  classical
  rw [RC108TV.labelledTV_contrast, singleton_tv_formula, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have he : RC108.contrast p
      (fun x => (1+pairH p u v c x)/2-(1-pairH p u v c x)/2)
      (fun x => det f x y)=c*(det f u y-det f v y) := by
    unfold RC108.contrast
    calc
      _ = ∑ x, c*(oneLabel u x*det f x y-oneLabel v x*det f x y) := by
        apply Finset.sum_congr rfl
        intro x _
        change p x*((1+pairH p u v c x)/2-(1-pairH p u v c x)/2)*det f x y = _
        rw [show (1+pairH p u v c x)/2-(1-pairH p u v c x)/2=pairH p u v c x by ring,
          pair_mass p u v c hp]
        ring
      _ = c*(det f u y-det f v y) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        have h (z : X) : ∑ x, oneLabel z x*det f x y=det f z y := by
          simpa using one_mass (fun _ : X => (1:ℝ)) f z y
        rw [h u,h v]
  rw [he,abs_mul,abs_of_nonneg hc]
  simp

-- The witnesses have prevalence exactly one half, not merely equal prevalence.
theorem balanced_pair_separates {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p : X → ℝ) (f : X → Y) (a : X → Z) (u v : X)
    (hp : ∀ x,0<p x) (hn : ∑ x,p x=1) (hf : f u≠f v) (ha : a u=a v) :
    ∃ b d : X → ℝ,
      (∀ x,0≤b x ∧ b x≤1 ∧ 0≤d x ∧ d x≤1) ∧
      (∑ x,p x*b x)=1/2 ∧ (∑ x,p x*d x)=1/2 ∧
      RC103.labelledTV p (det a) b d=0 ∧
      RC103.labelledTV p (det f) b d=2*min (p u) (p v) := by
  let c := min (p u) (p v)
  have hc : 0<c := lt_min (hp u) (hp v)
  let h := pairH p u v c
  have hh (x : X) : |h x|≤1 :=
    pairH_bound p u v c hp (le_of_lt hc) (min_le_left _ _) (min_le_right _ _) x
  have hpv := RC112.balanced_prevalence p h hn (pairH_centered p u v c hp)
  refine ⟨fun x => (1+h x)/2,fun x => (1-h x)/2,
    fun x => RC112.balanced_label_range (h x) (hh x),hpv.1,hpv.2,?_,?_⟩
  · change RC103.labelledTV p (det a) (fun x => (1+pairH p u v c x)/2)
      (fun x => (1-pairH p u v c x)/2)=0
    rw [weighted_pair_tv p a u v c hp (le_of_lt hc),singleton_tv_same _ a u v ha]
    norm_num
  · change RC103.labelledTV p (det f) (fun x => (1+pairH p u v c x)/2)
      (fun x => (1-pairH p u v c x)/2)=2*c
    rw [weighted_pair_tv p f u v c hp (le_of_lt hc),
      singleton_tv_separate _ f u v (by norm_num) (by norm_num) hf]
    ring

theorem balanced_no_extra_split {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p : X → ℝ) (f : X → Y) (a : X → Z)
    (hp : ∀ x,0<p x) (hn : ∑ x,p x=1)
    (he : ∀ b d : X → ℝ, (∀ x,0≤b x ∧ b x≤1 ∧ 0≤d x ∧ d x≤1) →
      (∑ x,p x*b x)=1/2 → (∑ x,p x*d x)=1/2 →
      RC103.labelledTV p (det f) b d=RC103.labelledTV p (det a) b d) :
    ∀ u v,a u=a v → f u=f v := by
  intro u v ha
  by_contra hf
  obtain ⟨b,d,hr,hb,hd,h0,h1⟩ := balanced_pair_separates p f a u v hp hn hf ha
  have h := he b d hr hb hd
  rw [h0,h1] at h
  have hc : 0 < min (p u) (p v) := lt_min (hp u) (hp v)
  linarith

-- A nonconstant binary root that is constant on each action fiber has
-- exactly the action partition. Complement identification is automatic.
theorem root_partition {X : Type*} (a q : X → Bool)
    (hn : ∃ u v,q u≠q v) (h : ∀ u v,a u=a v → q u=q v) :
    ∀ u v,q u=q v ↔ a u=a v := by
  intro u v
  constructor
  · intro hq
    by_contra ha
    have hc (z : X) : q z=q u := by
      by_cases hz : a z=a u
      · exact h z u hz
      · have hv : a z=a v := by
          cases hu : a u <;> cases hv : a v <;> cases hw : a z <;> simp_all
        exact (h z v hv).trans hq.symm
    obtain ⟨x,y,hxy⟩ := hn
    exact hxy ((hc x).trans (hc y).symm)
  · exact h u v

-- General storage lower bound for deterministic complete transcripts.
-- Observable root means its answer is a function of the trace.
theorem balanced_storage_lower {X Y P I : Type*} [Fintype X] [Fintype Y]
    [Fintype P] [Fintype I] (p : X → ℝ) (a : P → X → Bool)
    (f : P → X → Y) (pred : I → X → Bool) (root : P → I)
    (hp : ∀ x,0<p x) (hn : ∑ x,p x=1)
    (hcut : ∀ s t, (∀ u v,a s u=a s v ↔ a t u=a t v) → s=t)
    (hroot : ∀ t,∃ u v,pred (root t) u≠pred (root t) v)
    (hobs : ∀ t u v,f t u=f t v → pred (root t) u=pred (root t) v)
    (he : ∀ t (b d : X → ℝ), (∀ x,0≤b x ∧ b x≤1 ∧ 0≤d x ∧ d x≤1) →
      (∑ x,p x*b x)=1/2 → (∑ x,p x*d x)=1/2 →
      RC103.labelledTV p (det (f t)) b d=RC103.labelledTV p (det (a t)) b d) :
    Fintype.card P ≤ Fintype.card I := by
  have hpart (t : P) := root_partition (a t) (pred (root t)) (hroot t)
    (fun u v h => hobs t u v (balanced_no_extra_split p (f t) (a t) hp hn (he t) u v h))
  apply Fintype.card_le_of_injective root
  intro s t hst
  apply hcut s t
  intro u v
  have hs := hpart s u v
  have ht := hpart t u v
  rw [hst] at hs
  exact hs.symm.trans ht

end RC118
