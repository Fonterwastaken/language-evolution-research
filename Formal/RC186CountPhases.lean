import Mathlib

set_option autoImplicit false
namespace RC186

def bit (a : Bool) : ℝ := if a then 1 else 0

noncomputable def gain2 (r : ℝ) (a b c : Bool) : ℝ :=
  let u := (1+r)/2
  let v := (1-r)/2
  let m := (bit a+2*bit b+bit c)/4
  let z0 := u^2*bit a+2*u*v*bit b+v^2*bit c
  let z1 := u*v*bit a+(u^2+v^2)*bit b+u*v*bit c
  let z2 := v^2*bit a+2*u*v*bit b+u^2*bit c
  ((z0-m)^2+2*(z1-m)^2+(z2-m)^2)/4

def reduced2 (t : ℝ) (a b c : Bool) : ℝ :=
  8*(bit a-bit c)^2+4*(bit a-2*bit b+bit c)^2*t

noncomputable def gain3 (r : ℝ) (a b c d : Bool) : ℝ :=
  let u := (1+r)/2
  let v := (1-r)/2
  let m := (bit a+3*bit b+3*bit c+bit d)/8
  let z0 := u^3*bit a+3*u^2*v*bit b+3*u*v^2*bit c+v^3*bit d
  let z1 := u^2*v*bit a+(u^3+2*u*v^2)*bit b+(2*u^2*v+v^3)*bit c+u*v^2*bit d
  let z2 := u*v^2*bit a+(2*u^2*v+v^3)*bit b+(u^3+2*u*v^2)*bit c+u^2*v*bit d
  let z3 := v^3*bit a+3*u*v^2*bit b+3*u^2*v*bit c+u^3*bit d
  ((z0-m)^2+3*(z1-m)^2+3*(z2-m)^2+(z3-m)^2)/8

def reduced3 (t : ℝ) (a b c d : Bool) : ℝ :=
  12*(bit a+bit b-bit c-bit d)^2+
  12*(bit a-bit b-bit c+bit d)^2*t+
  4*(bit a-3*bit b+3*bit c-bit d)^2*t^2

def reduced4 (t : ℝ) (a b c d e : Bool) : ℝ :=
  16*(bit a+2*bit b-2*bit d-bit e)^2+
  24*(bit a-2*bit c+bit e)^2*t+
  16*(bit a-2*bit b+2*bit d-bit e)^2*t^2+
  4*(bit a-4*bit b+6*bit c-4*bit d+bit e)^2*t^3

theorem actual2 (r : ℝ) (a b c : Bool) :
    64*gain2 r a b c=r^2*reduced2 (r^2) a b c := by
  unfold gain2 reduced2
  ring

theorem actual3 (r : ℝ) (a b c d : Bool) :
    256*gain3 r a b c d=r^2*reduced3 (r^2) a b c d := by
  unfold gain3 reduced3
  ring

theorem two_classes (t : ℝ) (a b c : Bool) :
    reduced2 t a b c=0 ∨ reduced2 t a b c=8+4*t ∨
    reduced2 t a b c=16*t := by
  cases a <;> cases b <;> cases c <;>
    norm_num [reduced2,bit] <;> ring_nf <;> simp

theorem two_optimum (t : ℝ) (ht : 0<t) (a b c : Bool) :
    reduced2 t a b c≤ max (8+4*t) (16*t) := by
  rcases two_classes t a b c with h|h|h <;> rw [h]
  · exact le_trans (by linarith : 0≤8+4*t) (le_max_left _ _)
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem two_phase (t : ℝ) :
    (8+4*t≤16*t ↔ 2/3≤t) ∧ (8+4*t=16*t ↔ t=2/3) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem three_classes (t : ℝ) (a b c d : Bool) :
    reduced3 t a b c d=0 ∨ reduced3 t a b c d=12+12*t+4*t^2 ∨
    reduced3 t a b c d=12+12*t+36*t^2 ∨
    reduced3 t a b c d=48+16*t^2 ∨ reduced3 t a b c d=64*t^2 ∨
    reduced3 t a b c d=48*t := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [reduced3,bit] <;> ring_nf <;> simp

theorem three_strict (t : ℝ) (ht : 0<t) (ht1 : t<1) (a b c d : Bool) :
    reduced3 t a b c d≤48+16*t^2 ∧
    (reduced3 t a b c d=48+16*t^2 ↔ a=b ∧ c=d ∧ a≠c) := by
  have h2 : t^2<1 := by nlinarith [mul_pos (sub_pos.mpr ht1) (show 0<1+t by linarith)]
  have hn : 0≤t^2 := sq_nonneg t
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [reduced3,bit] <;> constructor <;> try nlinarith <;>
    try (constructor <;> intro hh <;> first | contradiction | nlinarith)

def T (t : ℝ) : ℝ := 144+24*t+16*t^2+36*t^3
def M (t : ℝ) : ℝ := 64+96*t+64*t^2+16*t^3
def P (t : ℝ) : ℝ := 256*t^3

theorem four_classes (t : ℝ) (a b c d e : Bool) :
    reduced4 t a b c d e=0 ∨
    reduced4 t a b c d e=16+24*t+16*t^2+4*t^3 ∨
    reduced4 t a b c d e=64+64*t^2+64*t^3 ∨
    reduced4 t a b c d e=T t ∨
    reduced4 t a b c d e=96*t+144*t^3 ∨
    reduced4 t a b c d e=16+24*t+16*t^2+196*t^3 ∨
    reduced4 t a b c d e=M t ∨
    reduced4 t a b c d e=16+24*t+144*t^2+36*t^3 ∨
    reduced4 t a b c d e=P t ∨
    reduced4 t a b c d e=96*t+16*t^3 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    norm_num [reduced4,bit,T,M,P] <;> ring_nf <;> simp

theorem four_mixture (t : ℝ) :
    16+24*t+16*t^2+196*t^3=(M t+3*P t)/4 := by
  unfold M P
  ring

theorem four_upper (t : ℝ) (ht : 0<t) (ht1 : t<1) (a b c d e : Bool) :
    reduced4 t a b c d e≤ max (T t) (max (M t) (P t)) := by
  have h2 : t^2<1 := by nlinarith [mul_pos (sub_pos.mpr ht1) (show 0<1+t by linarith)]
  have h3 : t^3<1 := by nlinarith [mul_pos (sub_pos.mpr ht1) (show 0<1+t+t^2 by positivity)]
  have hn2 : 0≤t^2 := sq_nonneg t
  have hn3 : 0≤t^3 := pow_nonneg (le_of_lt ht) 3
  have hm : 96*t+144*t^3<M t := by
    unfold M
    have H := mul_pos (sub_pos.mpr ht1) (show 0<1+t+2*t^2 by positivity)
    nlinarith
  have hT : T t≤ max (T t) (max (M t) (P t)) := le_max_left _ _
  have hM : M t≤ max (T t) (max (M t) (P t)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hP : P t≤ max (T t) (max (M t) (P t)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  rcases four_classes t a b c d e with h|h|h|h|h|h|h|h|h|h <;> rw [h]
  · exact le_trans (by unfold T; linarith) hT
  · exact le_trans (by unfold T; linarith) hT
  · exact le_trans (by unfold T; linarith) hT
  · exact hT
  · exact le_trans (le_of_lt hm) hM
  · rw [four_mixture]
    linarith
  · exact hM
  · exact le_trans (by unfold T; linarith) hT
  · exact hP
  · exact le_trans (by unfold T; linarith) hT

theorem four_attained (t : ℝ) :
    ∃ a b c d e : Bool, reduced4 t a b c d e=max (T t) (max (M t) (P t)) := by
  by_cases h : max (M t) (P t)≤T t
  · refine ⟨true,true,false,false,false,?_⟩
    rw [max_eq_left h]
    norm_num [reduced4,bit,T] <;> ring
  · rw [max_eq_right (le_of_lt (lt_of_not_ge h))]
    by_cases h' : P t≤M t
    · refine ⟨false,true,true,false,false,?_⟩
      rw [max_eq_left h']
      norm_num [reduced4,bit,M] <;> ring
    · refine ⟨false,true,false,true,false,?_⟩
      rw [max_eq_right (le_of_lt (lt_of_not_ge h'))]
      norm_num [reduced4,bit,P] <;> ring

-- Explicit high-noise spectral comparison, with the level-weight hypotheses stated.
theorem spectral_gap (t U L x y : ℝ) (ht : 0<t)
    (hL : L<1) (hgap : t*(1-L)<U-L)
    (hx : x≤t*L+t^2*(1-L)) (hy : t*U≤y) : x<y := by
  have H := mul_pos ht (sub_pos.mpr hgap)
  nlinarith

-- Two-block channel variance, including the complete equality case.
theorem block_optimum (s a b : ℝ) (hs : 0<s)
    (ha : 0≤a) (ha' : a≤1) (hb : 0≤b) (hb' : b≤1) :
    s^2*(a-b)^2/4≤s^2/4 ∧
    (s^2*(a-b)^2/4=s^2/4 ↔ (a=0 ∧ b=1) ∨ (a=1 ∧ b=0)) := by
  have h1 : -1≤a-b := by linarith
  have h2 : a-b≤1 := by linarith
  have hprod : 0≤(1-(a-b))*(1+(a-b)) := mul_nonneg (by linarith) (by linarith)
  have hsq : 0≤s^2 := sq_nonneg s
  constructor
  · nlinarith [mul_nonneg hsq hprod]
  · constructor
    · intro he
      have hzero : s^2*((a-b)^2-1)=0 := by nlinarith
      have H : (a-b)^2=1 := by
        have hh := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (pow_pos hs 2))
        linarith
      have hf : (a-b-1)*(a-b+1)=0 := by nlinarith
      rcases mul_eq_zero.mp hf with h|h
      · right
        constructor <;> linarith
      · left
        constructor <;> linarith
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> ring

end RC186
