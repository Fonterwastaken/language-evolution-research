import Formal.RC112Synthesis

set_option autoImplicit false
open scoped BigOperators
namespace RC115

-- Counts 1,2,3,4 encoded by Fin 4. Rules: at most two, and between two and three.
def f (x : Fin 4) : Bool := decide (x.val ≤ 1)
def g (x : Fin 4) : Bool := decide (x.val = 1 ∨ x.val = 2)
def first (z : Fin 4) : Bool := decide (z.val % 2 = 1)
def second (z : Fin 4) : Bool := decide (z.val / 2 = 1)
def swap (z : Fin 4) : Fin 4 := if z = 1 then 2 else if z = 2 then 1 else z

-- Integer row weights, denominator 16. All actual scene masses equal 1/4.
def same (x z : Fin 4) : ℕ :=
  if f x = g x then (if first z = f x then 8 else 0) else 4

def separate (x z : Fin 4) : ℕ :=
  (if first z = f x then 3 else 1) * (if second z = g x then 3 else 1)

def joint (Q : Fin 4 → Fin 4 → ℕ) (h : Fin 4 → Bool) (z : Fin 4) (y : Bool) : ℕ :=
  ∑ x, if h x = y then Q x z else 0

def l1 (Q : Fin 4 → Fin 4 → ℕ) : ℕ :=
  ∑ z, ((max (joint Q f z true) (joint Q g z true) - min (joint Q f z true) (joint Q g z true)) +
    (max (joint Q f z false) (joint Q g z false) - min (joint Q f z false) (joint Q g z false)))

def bayesNum (Q : Fin 4 → Fin 4 → ℕ) : ℕ :=
  ∑ z, (max (joint Q f z true) (joint Q g z true) +
    max (joint Q f z false) (joint Q g z false))

theorem normalized : (∀ x, (∑ z, same x z) = 16) ∧ (∀ x, (∑ z, separate x z) = 16) := by decide

theorem fair_meanings : (∑ x : Fin 4, if f x then (1:ℕ) else 0) = 2 ∧
    (∑ x : Fin 4, if g x then (1:ℕ) else 0) = 2 := by decide

theorem swap_involution : ∀ z, swap (swap z) = z := by decide

theorem exact_matching :
    (∀ z y, joint same f z y = joint same g z y) ∧
    (∀ z y, joint same f z y = joint separate f z y) ∧
    (∀ z y, joint same g z y = joint separate g (swap z) y) := by decide

-- TV = l1/128. Equal-prior Bayes success = bayesNum/128.
theorem exact_distinguishability : l1 same = 0 ∧ l1 separate = 32 ∧
    bayesNum same = 64 ∧ bayesNum separate = 80 := by decide

end RC115
