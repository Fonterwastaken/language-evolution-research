import Formal.RC140ImageMultiplier

set_option autoImplicit false
open scoped BigOperators Classical
namespace RC149
open RC136Syndrome RC140 RC122Posterior

-- The syndrome is represented by its actual finite coset, not an arbitrary
-- partition supplied as an extra hypothesis.
def related {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (A : G →+ H) (y z : H) : Prop := ∃ x, A x=y-z

noncomputable def coset {G H : Type*} [Fintype H] [AddCommGroup G]
    [AddCommGroup H] (A : G →+ H) (y : H) : Finset H :=
  Finset.univ.filter (related A y)

theorem mem_coset {G H : Type*} [Fintype H] [AddCommGroup G] [AddCommGroup H]
    (A : G →+ H) (y z : H) : z ∈ coset A y ↔ related A y z := by
  simp [coset]

theorem related_refl {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (A : G →+ H) (y : H) : related A y y := by
  exact ⟨0,by simp⟩

theorem related_symm {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (A : G →+ H) (y z : H) (h : related A y z) : related A z y := by
  obtain ⟨x,hx⟩ := h
  exact ⟨-x,by rw [map_neg,hx,neg_sub]⟩

theorem related_trans {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (A : G →+ H) (y z e : H) (h : related A y z) (h' : related A z e) :
    related A y e := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨u,hu⟩ := h'
  exact ⟨x+u,by rw [map_add,hx,hu,sub_add_sub_cancel]⟩

theorem coset_eq_iff {G H : Type*} [Fintype H] [AddCommGroup G] [AddCommGroup H]
    (A : G →+ H) (y z : H) : coset A y=coset A z ↔ z ∈ coset A y := by
  constructor
  · intro h
    rw [h,mem_coset]
    exact related_refl A z
  · intro h
    have hr := (mem_coset A y z).mp h
    ext e
    rw [mem_coset,mem_coset]
    exact ⟨related_trans A z y e (related_symm A y z hr),related_trans A y z e hr⟩

noncomputable def representative {H : Type*} [AddCommGroup H] (C : Finset H) : H :=
  if h : C.Nonempty then Classical.choose h else 0

theorem rep_mem {H : Type*} [AddCommGroup H] (C : Finset H) (h : C.Nonempty) :
    representative C ∈ C := by
  unfold representative
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem imageChar_add {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (A : G →+ H) (χ : G → ℂ) (hm : ∀ x y,χ (x+y)=χ x*χ y)
    (hk : ∀ x,A x=0 → χ x=1) (u v : H)
    (hu : ∃ x,A x=u) (hv : ∃ x,A x=v) :
    imageChar A χ (u+v)=imageChar A χ u*imageChar A χ v := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  subst u
  subst v
  rw [← map_add,imageChar_apply A χ hm hk,imageChar_apply A χ hm hk,
    imageChar_apply A χ hm hk,hm]

noncomputable def reflectEquiv (H : Type*) [AddCommGroup H] (y : H) : H ≃ H :=
  ⟨fun e => y-e,fun e => y-e,by intro e; exact sub_sub_cancel y e,
    by intro e; exact sub_sub_cancel y e⟩

-- Rewrite the sum on the image into a sum on the actual coset of y.
theorem image_to_coset {G H R : Type*} [Fintype H] [AddCommGroup G]
    [AddCommGroup H] [AddCommMonoid R] (A : G →+ H) (y : H) (f : H → H → R) :
    (∑ h,if ∃ x,A x=h then f (y-h) h else 0)=
      ∑ e ∈ coset A y,f e (y-e) := by
  classical
  calc
    _ = ∑ e,if ∃ x,A x=y-e then f (y-(y-e)) (y-e) else 0 :=
      ((reflectEquiv H y).sum_comp (fun h => if ∃ x,A x=h then f (y-h) h else 0)).symm
    _ = _ := by
      rw [coset,Finset.sum_filter]
      simp only [related,sub_sub_cancel]

noncomputable def mass {H : Type*} (w : H → ℝ) (C : Finset H) : ℝ :=
  ∑ e ∈ C,w e

noncomputable def forward {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (A : G →+ H) (w : H → ℝ) (χ : G → ℂ) (C : Finset H) : ℂ :=
  ∑ e ∈ C,(w e:ℂ)*imageChar A χ (e-representative C)

noncomputable def backward {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (A : G →+ H) (w : H → ℝ) (χ : G → ℂ) (C : Finset H) : ℂ :=
  ∑ e ∈ C,(w e:ℂ)*imageChar A χ (representative C-e)

theorem coset_moment_factor {G H : Type*} [Fintype H] [AddCommGroup G]
    [AddCommGroup H] (A : G →+ H) (w : H → ℝ) (χ : G → ℂ)
    (hm : ∀ x y,χ (x+y)=χ x*χ y) (hk : ∀ x,A x=0 → χ x=1)
    (C : Finset H) (y : H) (hy : coset A y=C) :
    (∑ e ∈ C,(w e:ℂ)*imageChar A χ (y-e))=
      imageChar A χ (y-representative C)*backward A w χ C := by
  have hy' : y ∈ C := by rw [← hy,mem_coset]; exact related_refl A y
  have hr : representative C ∈ C := rep_mem C ⟨y,hy'⟩
  have hyr : related A y (representative C) := (mem_coset A y _).mp (hy.symm ▸ hr)
  unfold backward
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hye : related A y e := (mem_coset A y e).mp (hy.symm ▸ he)
  have hre : related A (representative C) e :=
    related_trans A _ y e (related_symm A _ _ hyr) hye
  have hfac := imageChar_add A χ hm hk (y-representative C)
    (representative C-e) hyr hre
  rw [sub_add_sub_cancel] at hfac
  rw [hfac]
  ring

-- Generic finite grouping by an actual map, with no cardinality normalization.
theorem group_sum {Y C R : Type*} [Fintype Y] [Fintype C]
    [AddCommMonoid R] (c : Y → C) (f : Y → R) :
    (∑ y,f y)=∑ z,∑ y,if c y=z then f y else 0 := by
  classical
  calc
    _ = ∑ y,∑ z,if c y=z then f y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      simp
    _ = _ := Finset.sum_comm

-- Full syndrome grouping of the actual Fourier multiplier. Each realized
-- coset is counted exactly once; unrealized subsets contribute zero.
theorem actual_syndrome_multiplier {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] (A : G →+ H) (w : H → ℝ) (χ : G → ℂ)
    (hm : ∀ x y,χ (x+y)=χ x*χ y) (hk : ∀ x,A x=0 → χ x=1) :
    (∑ v,(kernel A w 0 v:ℂ)*χ v)=
      ∑ C : Finset H,if ∃ y,coset A y=C then
        forward A w χ C*backward A w χ C/(mass w C:ℂ) else 0 := by
  classical
  rw [actual_image_multiplier A w χ hm hk]
  let F : H → ℂ := fun y => (w y:ℂ)*
    (∑ e ∈ coset A y,(w e:ℂ)*imageChar A χ (y-e))/(mass w (coset A y):ℂ)
  have he (y : H) :
      (w y:ℂ)*(∑ h,if ∃ x,A x=h then (w (y-h):ℂ)*imageChar A χ h else 0)/
        ((∑ h,if ∃ x,A x=h then w (y-h) else 0:ℝ):ℂ)=F y := by
    unfold F mass
    have hnum :
        (∑ h : H,if ∃ x,A x=h then (w (y-h):ℂ)*imageChar A χ h else 0)=
          ∑ e ∈ coset A y,(w e:ℂ)*imageChar A χ (y-e) := by
      calc
        _ = ∑ e : H,if ∃ x,A x=y-e then
            (w (y-(y-e)):ℂ)*imageChar A χ (y-e) else 0 := by
          exact ((reflectEquiv H y).sum_comp (fun h : H =>
            if ∃ x,A x=h then (w (y-h):ℂ)*imageChar A χ h else 0)).symm
        _ = _ := by
          rw [coset,Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro e _
          by_cases h : ∃ x,A x=y-e
          · simp [related,h,sub_sub_cancel]
          · simp [related,h]
    have hden :
        (∑ h : H,if ∃ x,A x=h then w (y-h) else 0)=
          ∑ e ∈ coset A y,w e := by
      calc
        _ = ∑ e : H,if ∃ x,A x=y-e then w (y-(y-e)) else 0 := by
          exact ((reflectEquiv H y).sum_comp (fun h : H =>
            if ∃ x,A x=h then w (y-h) else 0)).symm
        _ = _ := by
          rw [coset,Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro e _
          by_cases h : ∃ x,A x=y-e
          · simp [related,h,sub_sub_cancel]
          · simp [related,h]
    rw [hnum,hden]
  simp only [he]
  rw [group_sum (coset A) F]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hc : ∃ y,coset A y=C
  · rw [if_pos hc]
    obtain ⟨r,hr⟩ := hc
    have hmem (y : H) : coset A y=C ↔ y ∈ C := by
      rw [← hr,eq_comm,coset_eq_iff]
    calc
      _ = ∑ y ∈ C,F y := by
        have hfilter : Finset.univ.filter (fun y : H => coset A y=C)=C := by
          ext y
          simp [hmem y]
        calc
          _ = ∑ y ∈ Finset.univ.filter (fun y : H => coset A y=C),F y := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro y _
            by_cases h : coset A y=C <;> simp [h]
          _ = _ := by rw [hfilter]
      _ = ∑ y ∈ C,((w y:ℂ)*imageChar A χ (y-representative C))*
          backward A w χ C/(mass w C:ℂ) := by
        apply Finset.sum_congr rfl
        intro y hy
        have hcy := (hmem y).mpr hy
        change (w y:ℂ)*(∑ e ∈ coset A y,(w e:ℂ)*imageChar A χ (y-e))/
          (mass w (coset A y):ℂ)=_
        rw [hcy,coset_moment_factor A w χ hm hk C y hcy]
        ring
      _ = _ := by
        simp only [forward,div_eq_mul_inv,Finset.sum_mul]
  · rw [if_neg hc]
    have hn (y : H) : coset A y≠C := fun h => hc ⟨y,h⟩
    simp [hn]

-- For unitary characters, the two factors are complex conjugates.
theorem backward_conjugate {G H : Type*} [Fintype H] [AddCommGroup G]
    [AddCommGroup H] (A : G →+ H) (w : H → ℝ) (χ : G → ℂ)
    (hm : ∀ x y,χ (x+y)=χ x*χ y) (hk : ∀ x,A x=0 → χ x=1)
    (hu : ∀ x,χ (-x)=star (χ x)) (C : Finset H) (hC : ∃ y,coset A y=C) :
    backward A w χ C=star (forward A w χ C) := by
  obtain ⟨y,hy⟩ := hC
  have hny : y ∈ C := by rw [← hy,mem_coset]; exact related_refl A y
  have hr : representative C ∈ C := rep_mem C ⟨y,hny⟩
  unfold backward forward
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hre := related_trans A e y (representative C)
    (related_symm A y e ((mem_coset A y e).mp (hy.symm ▸ he)))
    ((mem_coset A y _).mp (hy.symm ▸ hr))
  obtain ⟨x,hx⟩ := hre
  have hn : A (-x)=representative C-e := by rw [map_neg,hx,neg_sub]
  rw [← hn,← hx,imageChar_apply A χ hm hk,imageChar_apply A χ hm hk,hu]
  simp [star_mul, mul_comm]

theorem actual_unitary_syndrome {G H : Type*} [Fintype G] [Fintype H]
    [AddCommGroup G] [AddCommGroup H] (A : G →+ H) (w : H → ℝ) (χ : G → ℂ)
    (hm : ∀ x y,χ (x+y)=χ x*χ y) (hk : ∀ x,A x=0 → χ x=1)
    (hu : ∀ x,χ (-x)=star (χ x)) :
    (∑ v,(kernel A w 0 v:ℂ)*χ v)=
      ∑ C : Finset H,if ∃ y,coset A y=C then
        forward A w χ C*star (forward A w χ C)/(mass w C:ℂ) else 0 := by
  rw [actual_syndrome_multiplier A w χ hm hk]
  apply Finset.sum_congr rfl
  intro C _
  by_cases h : ∃ y,coset A y=C
  · simp only [if_pos h,backward_conjugate A w χ hm hk hu C h]
  · simp [h]

end RC149
