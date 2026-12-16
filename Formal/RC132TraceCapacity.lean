import Formal.RC125HiddenSeed
import Formal.RC118Storage

set_option autoImplicit false
open scoped BigOperators
namespace RC132
open RC109Info

-- The policy takes the entire observed history, and either stops or queries
-- a stored predicate. A complete transcript includes query identities and answers.
def follows {I : Type*} [DecidableEq I]
    (policy : List (I × Bool) → Option I) :
    List (I × Bool) → List (I × Bool) → Bool
  | hist, [] => decide (policy hist=none)
  | hist, a::rest => decide (policy hist=some a.1) &&
      follows policy (hist++[a]) rest

def compatible {I X : Type*} (pred : I → X → Bool) (x : X) :
    List (I × Bool) → Bool
  | [] => true
  | a::rest => (pred a.1 x == a.2) && compatible pred x rest

def possible {I X : Type*} [DecidableEq I]
    (policy : List (I × Bool) → Option I) (pred : I → X → Bool) (x : X) :
    List (I × Bool) → List (I × Bool) → Bool
  | hist, [] => decide (policy hist=none)
  | hist, a::rest => decide (policy hist=some a.1) &&
      (pred a.1 x == a.2) && possible policy pred x (hist++[a]) rest

-- Actual recursive trace generation, rather than a postulated factorization.
theorem possible_factor {I X : Type*} [DecidableEq I]
    (policy : List (I × Bool) → Option I) (pred : I → X → Bool)
    (x : X) (hist trace : List (I × Bool)) :
    possible policy pred x hist trace =
      (follows policy hist trace && compatible pred x trace) := by
  induction trace generalizing hist with
  | nil => simp [possible,follows,compatible]
  | cons a rest ih =>
    simp only [possible,follows,compatible,ih]
    simp only [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

noncomputable def traceLaw {I X : Type*} [DecidableEq I]
    (policy : List (I × Bool) → Option I) (pred : I → X → Bool)
    (x : X) (trace : List (I × Bool)) : ℝ :=
  if possible policy pred x [] trace then 1 else 0

theorem trace_factor {I X : Type*} [DecidableEq I]
    (policy : List (I × Bool) → Option I) (pred : I → X → Bool)
    (x : X) (trace : List (I × Bool)) :
    traceLaw policy pred x trace =
      (if follows policy [] trace then 1 else 0) *
        (if compatible pred x trace then 1 else 0) := by
  unfold traceLaw
  rw [possible_factor]
  cases hf : follows policy [] trace <;> cases hc : compatible pred x trace <;>
    norm_num [hf,hc]

-- A finite collection of candidate complete traces. The equality is algebraic
-- even before proving that the chosen trace collection exhausts termination.
theorem actual_hidden_trace_tv {I X Y S : Type*} [DecidableEq I]
    [Fintype X] [Fintype Y] [Fintype S]
    (p b d : X → ℝ) (w : S → ℝ)
    (policy : S → List (I × Bool) → Option I) (pred : I → X → Bool)
    (tr : Y → List (I × Bool)) (hw : ∀ s,0≤w s) :
    RC103.labelledTV p (RC125.hidden w (fun s x y => traceLaw (policy s) pred x (tr y))) b d =
      ∑ s,w s*RC103.labelledTV p (fun x y => traceLaw (policy s) pred x (tr y)) b d := by
  apply RC125.hidden_mixture_tv p b d w
    (fun s x y => traceLaw (policy s) pred x (tr y))
    (fun s y => if follows (policy s) [] (tr y) then 1 else 0)
    (fun x y => if compatible pred x (tr y) then 1 else 0) hw
  · intro s y
    split_ifs <;> norm_num
  · intro s x y
    exact trace_factor (policy s) pred x (tr y)

theorem nonnegative_component_zero {S : Type*} [Fintype S]
    (w D : S → ℝ) (hw : ∀ i,0≤w i) (hD : ∀ i,0≤D i)
    (hs : ∑ i,w i*D i=0) (i : S) (hi : 0<w i) : D i=0 := by
  classical
  have hh : w i*D i≤∑ j,w j*D j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hD j)) (Finset.mem_univ i)
  rw [hs] at hh
  have hz : w i*D i=0 := le_antisymm hh (mul_nonneg (hw i) (hD i))
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hi)

theorem deterministic_garbling {X Y Z : Type*} [Fintype Y]
    (f : X → Y) (decode : Y → Z) (a : X → Z)
    (h : ∀ x,decode (f x)=a x) :
    RC102.garble (det f) (det decode)=det a := by
  classical
  funext x z
  unfold RC102.garble
  rw [Finset.sum_eq_single (f x)]
  · simp [det,h x]
  · intro y _ hy
    simp [det,Ne.symm hy]
  · simp

theorem perfect_action_tv_lower {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p b d : X → ℝ) (f : X → Y) (decode : Y → Z) (a : X → Z)
    (h : ∀ x,decode (f x)=a x) :
    RC103.labelledTV p (det a) b d ≤ RC103.labelledTV p (det f) b d := by
  have hn : ∀ y z,0≤det decode y z := by
    classical
    intro y z
    unfold det
    split_ifs <;> norm_num
  have hh := RC108TV.labelledTV_garble p (det f) (det decode) b d hn (det_row decode)
  rw [deterministic_garbling f decode a h] at hh
  exact hh

-- General finite randomized perfect policies on one common inventory.
-- For each task the visible-trace TV equals the weighted component TV
-- by actual_hidden_trace_tv when full traces are used.
theorem randomized_storage_lower {X Y T I S : Type*}
    [Fintype X] [Fintype Y] [Fintype T] [Fintype I] [Fintype S]
    (p : X → ℝ) (a : T → X → Bool)
    (f : T → S → X → Y) (decode : T → S → Y → Bool)
    (pred : I → X → Bool) (root : T → S → I) (w : T → S → ℝ)
    (hp : ∀ x,0<p x) (hn : ∑ x,p x=1)
    (hw : ∀ t i,0≤w t i) (hs : ∀ t,∑ i,w t i=1)
    (hc : ∀ t s, (∀ u v,a t u=a t v ↔ a s u=a s v) → t=s)
    (hperf : ∀ t i x,decode t i (f t i x)=a t x)
    (hroot : ∀ t i,0<w t i → ∃ u v,pred (root t i) u≠pred (root t i) v)
    (hobs : ∀ t i u v,f t i u=f t i v → pred (root t i) u=pred (root t i) v)
    (he : ∀ t (b d : X → ℝ), (∀ x,0≤b x ∧ b x≤1 ∧ 0≤d x ∧ d x≤1) →
      (∑ x,p x*b x)=1/2 → (∑ x,p x*d x)=1/2 →
      (∑ i,w t i*RC103.labelledTV p (det (f t i)) b d)=RC103.labelledTV p (det (a t)) b d) :
    Fintype.card T≤Fintype.card I := by
  classical
  have hex : ∀ t,∃ i,0<w t i := by
    intro t
    by_contra! h
    have hh : (∑ i,w t i)≤0 := Finset.sum_nonpos (fun i _ => h i)
    rw [hs t] at hh
    norm_num at hh
  choose sel hsel using hex
  apply RC118.balanced_storage_lower p a (fun t => f t (sel t)) pred
    (fun t => root t (sel t)) hp hn hc
    (fun t => hroot t (sel t) (hsel t))
    (fun t u v h => hobs t (sel t) u v h)
  intro t b d hr hb hd
  let V : ℝ := RC103.labelledTV p (det (a t)) b d
  let D : S → ℝ := fun i => RC103.labelledTV p (det (f t i)) b d-V
  have hD (i : S) : 0≤D i :=
    sub_nonneg.mpr (perfect_action_tv_lower p b d (f t i) (decode t i) (a t) (hperf t i))
  have havg : ∑ i,w t i*D i=0 := by
    calc
      _ = ∑ i,(w t i*RC103.labelledTV p (det (f t i)) b d-w t i*V) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [D]
        ring
      _ = (∑ i,w t i*RC103.labelledTV p (det (f t i)) b d)-
          (∑ i,w t i)*V := by
        rw [Finset.sum_sub_distrib,Finset.sum_mul]
      _ = 0 := by rw [he t b d hr hb hd,hs t,one_mul]; simp [V]
  have hz := nonnegative_component_zero (w t) D (hw t) hD havg (sel t) (hsel t)
  exact sub_eq_zero.mp hz

end RC132
