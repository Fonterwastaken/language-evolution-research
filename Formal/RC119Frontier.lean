import Formal.RC110Submission

set_option autoImplicit false
namespace RC119

-- This is the exact interpolation step for two feasible policies in the SAME
-- dictionary. The policy-specific margins and legality are separate obligations.
theorem segment_attainment (a b va vb B : ℝ) (hab : a<b)
    (hlo : a≤B) (hhi : B≤b) :
    ∃ θ : ℝ, 0≤θ ∧ θ≤1 ∧
      (1-θ)*a+θ*b=B ∧
      (1-θ)*va+θ*vb=va+(B-a)/(b-a)*(vb-va) := by
  have hd : 0<b-a := sub_pos.mpr hab
  refine ⟨(B-a)/(b-a),div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hd),?_,?_,?_⟩
  · exact (div_le_iff₀ hd).2 (by linarith)
  · field_simp [ne_of_gt hd] <;> ring
  · ring

theorem upper_supports (q w2 w3 d g R V B : ℝ)
    (hg : 0<g) (hR : R≤B) (hv : 0≤V)
    (hm : V+12*R≥2*q*w2+w3*(2*q+12*q*d))
    (hl : g*V+2*R≥q*w2/3+2*q*w3*(g+d)) :
    max 0 (max (2*q*(w2+w3)-12*(B-q*w3*d))
      (2*q*w3-2*(B-(q*w3*d+q*w2/6))/g))≤V := by
  apply max_le hv
  apply max_le
  · nlinarith only [hm,hR]
  · have h : (2*q*w3-2*(B-(q*w3*d+q*w2/6))/g)*g≤V*g := by
      have he : (2*q*w3-2*(B-(q*w3*d+q*w2/6))/g)*g=
          2*q*w3*g-2*(B-(q*w3*d+q*w2/6)) := by
        field_simp [ne_of_gt hg] <;> ring
      rw [he]
      nlinarith only [hl,hR]
    by_contra hn
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right (lt_of_not_ge hn) hg)

-- The two upper affine lines meet at the middle budget; which is dominant
-- is determined only by the slope ordering 1/6 ≤ g.
theorem upper_line_order (q w2 w3 d g B : ℝ) (hg : 0<g) (hg' : 1/6≤g) :
    let B1 := q*w3*d+q*w2/6
    let L := 2*q*(w2+w3)-12*(B-q*w3*d)
    let U := 2*q*w3-2*(B-B1)/g
    (B≤B1 → U≤L) ∧ (B1≤B → L≤U) := by
  dsimp
  have e : (2*q*(w2+w3)-12*(B-q*w3*d)-
      (2*q*w3-2*(B-(q*w3*d+q*w2/6))/g))*g =
      (12*g-2)*(q*w3*d+q*w2/6-B) := by
    field_simp [ne_of_gt hg] <;> ring
  have hs : 0≤12*g-2 := by linarith
  constructor
  · intro h
    have hh := mul_nonneg hs (sub_nonneg.mpr h)
    rw [← e] at hh
    apply sub_nonneg.mp
    by_contra hn
    exact (not_lt_of_ge hh) (mul_neg_of_neg_of_pos (lt_of_not_ge hn) hg)
  · intro h
    have hh := mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h)
    rw [← e] at hh
    apply sub_nonpos.mp
    by_contra hn
    exact (not_lt_of_ge hh) (mul_pos (lt_of_not_ge hn) hg)

end RC119
