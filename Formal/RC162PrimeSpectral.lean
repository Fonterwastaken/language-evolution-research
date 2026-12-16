import Formal.RC149SyndromeClosure
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit false
open scoped BigOperators
namespace RC162

-- The dual-coordinate identification is the actual standard-basis equivalence.
noncomputable def dot {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (s : I → ZMod p) : (I → ZMod p) →ₗ[ZMod p] ZMod p :=
  Module.piEquiv I (ZMod p) (ZMod p) s

theorem dot_formula {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (s x : I → ZMod p) : dot s x=∑ i,x i*s i := by
  simpa only [dot,smul_eq_mul] using
    Module.piEquiv_apply_apply I (ZMod p) (ZMod p) s x

theorem dot_symm {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (s x : I → ZMod p) : dot s x=dot x s := by
  rw [dot_formula,dot_formula]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

noncomputable def character {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (s x : I → ZMod p) : ℂ := ZMod.stdAddChar (dot s x)

theorem character_add {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (s x y : I → ZMod p) : character s (x+y)=character s x*character s y := by
  unfold character
  rw [map_add,AddChar.map_add_eq_mul]

theorem character_one_iff {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (s x : I → ZMod p) : character s x=1 ↔ dot s x=0 := by
  unfold character
  rw [← (ZMod.stdAddChar (N:=p)).map_zero_eq_one,
    ZMod.injective_stdAddChar.eq_iff]

theorem character_symm {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (s x : I → ZMod p) : character s x=character x s := by
  unfold character
  rw [dot_symm]

theorem character_neg {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (s x : I → ZMod p) : character s (-x)=star (character s x) := by
  unfold character
  rw [map_neg,ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

theorem dot_single {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I] [DecidableEq I]
    (s : I → ZMod p) (i : I) : dot s (Pi.single i 1)=s i := by
  rw [dot_formula]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply,Ne.symm hj]
  · simp

-- The row space is represented by the actual transpose action on dual
-- coordinates, rather than a hypothesis equating it with the annihilator.
theorem annihilator_iff_row {p : ℕ} [Fact p.Prime]
    {I J : Type*} [Fintype I] [Fintype J]
    (A : (I → ZMod p) →ₗ[ZMod p] (J → ZMod p)) (s : I → ZMod p) :
    (∀ x,A x=0 → character s x=1) ↔
      ∃ t : J → ZMod p, ∀ x,dot s x=dot t (A x) := by
  constructor
  · intro h
    have hm : dot s ∈ (LinearMap.ker A).dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator (dot s)).mpr
      intro x hx
      exact (character_one_iff s x).mp (h x (LinearMap.mem_ker.mp hx))
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hm
    obtain ⟨f,hf⟩ := hm
    obtain ⟨t,ht⟩ := (Module.piEquiv J (ZMod p) (ZMod p)).surjective f
    refine ⟨t,fun x => ?_⟩
    have hfx := DFunLike.congr_fun hf x
    change f (A x)=dot s x at hfx
    rw [← hfx]
    change f (A x)=Module.piEquiv J (ZMod p) (ZMod p) t (A x)
    rw [ht]
  · rintro ⟨t,ht⟩ x hx
    apply (character_one_iff s x).mpr
    rw [ht,hx,map_zero]

theorem row_coordinates {p : ℕ} [Fact p.Prime]
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (A : (I → ZMod p) →ₗ[ZMod p] (J → ZMod p))
    (s : I → ZMod p) :
    (∀ x,A x=0 → character s x=1) ↔
      ∃ t : J → ZMod p, ∀ i,s i=dot t (A (Pi.single i 1)) := by
  rw [annihilator_iff_row]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,fun i => (dot_single s i).symm.trans (ht (Pi.single i 1))⟩
  · rintro ⟨t,ht⟩
    refine ⟨t,fun x => ?_⟩
    have he : dot s=(dot t).comp A := by
      apply (Pi.basisFun (ZMod p) I).ext
      intro i
      rw [Pi.basisFun_apply,dot_single,LinearMap.comp_apply,ht]
    exact DFunLike.congr_fun he x

theorem character_sum {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (u : I → ZMod p) :
    (∑ s : I → ZMod p, character s u)=
      if u=0 then (Fintype.card (I → ZMod p):ℂ) else 0 := by
  classical
  by_cases hu : u=0
  · subst u
    have h (s : I → ZMod p) : character s 0=1 :=
      (character_one_iff s 0).mpr (map_zero _)
    simp [h]
  · rw [if_neg hu]
    have he : ∃ i,u i≠0 := by
      by_contra! h
      exact hu (funext h)
    obtain ⟨i,hi⟩ := he
    let z : I → ZMod p := Pi.single i 1
    have hz : character z u≠1 := by
      rw [character_symm,ne_eq,character_one_iff,dot_single]
      exact hi
    let L : ℂ := ∑ s : I → ZMod p,character s u
    have hh : L*character z u=L := by
      calc
        _ = ∑ s : I → ZMod p,character (s+z) u := by
          unfold L
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s _
          rw [character_symm (s+z) u,character_add,
            character_symm u s,character_symm u z]
        _ = L := (RC122Posterior.shift z).sum_comp (fun s => character s u)
    have h0 : L*(character z u-1)=0 := by rw [mul_sub,mul_one,hh,sub_self]
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hz)

-- An exact Fourier inversion identity establishes completeness directly.
theorem character_inversion {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    [DecidableEq I] (f : (I → ZMod p) → ℂ) (x : I → ZMod p) :
    (∑ s : I → ZMod p,(∑ y : I → ZMod p,f y*character s y)*character s (-x))=
      (Fintype.card (I → ZMod p):ℂ)*f x := by
  classical
  calc
    _ = ∑ s : I → ZMod p,∑ y : I → ZMod p,f y*character s (y-x) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      rw [sub_eq_add_neg,character_add]
      ring
    _ = ∑ y : I → ZMod p,f y*(∑ s : I → ZMod p,character s (y-x)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [character_sum,sub_eq_zero,mul_ite,mul_zero]
      simp [mul_comm]

theorem actual_prime_eigen {p : ℕ} [Fact p.Prime] {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : (I → ZMod p) →ₗ[ZMod p] (J → ZMod p)) (w : (J → ZMod p) → ℝ)
    (s x : I → ZMod p) :
    (∑ y,(RC122Posterior.kernel A.toAddMonoidHom w x y:ℂ)*character s y)=
      character s x*(∑ z,(RC122Posterior.kernel A.toAddMonoidHom w 0 z:ℂ)*character s z) :=
  RC122Posterior.actual_character_eigen A.toAddMonoidHom w (character s) (character_add s) x

theorem outside_row_zero {p : ℕ} [Fact p.Prime] {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : (I → ZMod p) →ₗ[ZMod p] (J → ZMod p)) (w : (J → ZMod p) → ℝ)
    (s : I → ZMod p) (h : ¬∃ t : J → ZMod p,∀ x,dot s x=dot t (A x)) :
    (∑ v,(RC122Posterior.kernel A.toAddMonoidHom w 0 v:ℂ)*character s v)=0 := by
  have hn : ¬∀ x,A x=0 → character s x=1 := fun hh =>
    h ((annihilator_iff_row A s).mp hh)
  push_neg at hn
  obtain ⟨z,hz,hc⟩ := hn
  exact RC122Posterior.invisible_character_zero A.toAddMonoidHom w
    (character s) (character_add s) z hz hc

end RC162
