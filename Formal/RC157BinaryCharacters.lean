import Formal.RC122Posterior
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
open scoped BigOperators
namespace RC157

-- Characters on the actual binary field, not arbitrary assumed characters.
noncomputable def zsign (a b : ZMod 2) : ℂ := if a*b=0 then 1 else -1

theorem zsign_add (a b c : ZMod 2) :
    zsign a (b+c)=zsign a b*zsign a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [zsign] <;> decide

noncomputable def character {I : Type*} [Fintype I] [DecidableEq I] (s x : I → ZMod 2) : ℂ :=
  ∏ i,zsign (s i) (x i)

theorem character_add {I : Type*} [Fintype I] [DecidableEq I] (s x y : I → ZMod 2) :
    character s (x+y)=character s x*character s y := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact zsign_add (s i) (x i) (y i)

theorem zsign_ne_zero (a b : ZMod 2) : zsign a b≠0 := by
  unfold zsign
  split_ifs <;> norm_num

theorem character_ne_zero {I : Type*} [Fintype I] [DecidableEq I] (s x : I → ZMod 2) :
    character s x≠0 := by
  unfold character
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => zsign_ne_zero (s i) (x i))

theorem actual_binary_eigen {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    [AddCommGroup H] (A : (I → ZMod 2) →+ H) (w : H → ℝ)
    (s x : I → ZMod 2) :
    (∑ y,(RC122Posterior.kernel A w x y:ℂ)*character s y)=
      character s x*(∑ z,(RC122Posterior.kernel A w 0 z:ℂ)*character s z) := by
  exact RC122Posterior.actual_character_eigen A w (character s) (character_add s) x

end RC157
