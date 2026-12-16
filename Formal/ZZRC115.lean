import Formal.ZRC110

set_option autoImplicit false
open scoped BigOperators
namespace RC115

-- Actual uniform-prior posterior kernel; zero-evidence observations contribute zero.
noncomputable def evidence {X Y : Type*} [Fintype X] (L : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x, L x y

noncomputable def bayesKernel {X Y : Type*} [Fintype X] [Fintype Y]
    (L : X → Y → ℝ) (x z : X) : ℝ :=
  ∑ y, L x y*L z y/evidence L y

theorem bayes_symmetric {X Y : Type*} [Fintype X] [Fintype Y]
    (L : X → Y → ℝ) (x z : X) : bayesKernel L x z=bayesKernel L z x := by
  unfold bayesKernel
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm (L x y) (L z y)]

theorem bayes_row {X Y : Type*} [Fintype X] [Fintype Y]
    (L : X → Y → ℝ) (hp : ∀ x y,0≤L x y) (hr : ∀ x,∑ y,L x y=1) (x : X) :
    ∑ z,bayesKernel L x z=1 := by
  classical
  unfold bayesKernel
  rw [Finset.sum_comm]
  calc
    _ = ∑ y,L x y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_div,← Finset.mul_sum]
      change L x y*evidence L y/evidence L y=L x y
      by_cases h : evidence L y=0
      · have hb : L x y≤evidence L y := Finset.single_le_sum (f:=fun z => L z y)
          (fun z _ => hp z y) (Finset.mem_univ x)
        have hz : L x y=0 := le_antisymm (by linarith) (hp x y)
        simp [h,hz]
      · field_simp [h]
    _ = 1 := hr x

theorem evidence_covariance {X Y : Type*} [Fintype X] (L : X → Y → ℝ)
    (s : X ≃ X) (t : Y ≃ Y) (h : ∀ x y,L (s x) (t y)=L x y) (y : Y) :
    evidence L (t y)=evidence L y := by
  unfold evidence
  calc
    _ = ∑ x,L (s x) (t y) := (s.sum_comp (fun x => L x (t y))).symm
    _ = _ := by simp only [h]

theorem bayes_covariance {X Y : Type*} [Fintype X] [Fintype Y] (L : X → Y → ℝ)
    (s : X ≃ X) (t : Y ≃ Y) (h : ∀ x y,L (s x) (t y)=L x y) (x z : X) :
    bayesKernel L (s x) (s z)=bayesKernel L x z := by
  unfold bayesKernel
  calc
    _ = ∑ y,L (s x) (t y)*L (s z) (t y)/evidence L (t y) :=
      (t.sum_comp (fun y => L (s x) y*L (s z) y/evidence L y)).symm
    _ = _ := by simp only [h,evidence_covariance L s t h]

-- This is a genuine likelihood derived from additive noise, written multiplicatively.
noncomputable def noiseL {G H : Type*} [Group G] [Group H]
    (A : G →* H) (w : H → ℝ) (x : G) (y : H) : ℝ := w ((A x)⁻¹*y)

theorem noise_covariance {G H : Type*} [Group G] [Group H]
    (A : G →* H) (w : H → ℝ) (g x : G) (y : H) :
    noiseL A w (g*x) (A g*y)=noiseL A w x y := by
  simp [noiseL,mul_assoc]

theorem noise_kernel_shift {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (A : G →* H) (w : H → ℝ) (g x z : G) :
    bayesKernel (noiseL A w) (g*x) (g*z)=bayesKernel (noiseL A w) x z := by
  exact bayes_covariance (noiseL A w) (Equiv.mulLeft g) (Equiv.mulLeft (A g))
    (noise_covariance A w g) x z

theorem bayes_character {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (A : G →* H) (w : H → ℝ) (χ : G → ℂ) (hm : ∀ x z,χ (x*z)=χ x*χ z) (x : G) :
    (∑ z, (bayesKernel (noiseL A w) x z : ℂ)*χ z) =
      χ x*(∑ z,(bayesKernel (noiseL A w) 1 z : ℂ)*χ z) := by
  calc
    _ = ∑ z,(bayesKernel (noiseL A w) x (x*z) : ℂ)*χ (x*z) :=
      ((Equiv.mulLeft x).sum_comp (fun z => (bayesKernel (noiseL A w) x z : ℂ)*χ z)).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      have h := noise_kernel_shift A w x 1 z
      rw [mul_one] at h
      rw [h,hm]
      ring

theorem kernel_invisible_character {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (A : G →* H) (w : H → ℝ) (χ : G → ℂ) (hm : ∀ x z,χ (x*z)=χ x*χ z)
    (g : G) (hg : A g=1) (hc : χ g≠1) :
    (∑ z,(bayesKernel (noiseL A w) 1 z : ℂ)*χ z)=0 := by
  let S := ∑ z,(bayesKernel (noiseL A w) 1 z : ℂ)*χ z
  have he (z : G) : bayesKernel (noiseL A w) 1 (g*z)=bayesKernel (noiseL A w) 1 z := by
    unfold bayesKernel
    simp [noiseL,hg]
  have h : S=χ g*S := by
    calc
      S = ∑ z,(bayesKernel (noiseL A w) 1 (g*z) : ℂ)*χ (g*z) :=
        ((Equiv.mulLeft g).sum_comp (fun z => (bayesKernel (noiseL A w) 1 z : ℂ)*χ z)).symm
      _ = _ := by
        unfold S
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [he,hm]
        ring
  have hz : (χ g-1)*S=0 := by rw [sub_mul,one_mul,← h,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)

-- Affine decision-payoff envelope cannot assign a larger slope to a smaller score.
theorem affine_no_cross (x y a b c d : ℝ) (hxy : x<y) (hab : a<b)
    (hx : a*x+c≤b*x+d) (hy : b*y+d≤a*y+c) : False := by
  nlinarith only [hx,hy,mul_pos (sub_pos.mpr hab) (sub_pos.mpr hxy)]

theorem optimal_affine_order {X I : Type*} (e : X → ℝ) (s c : I → ℝ) (f : X → I)
    (hopt : ∀ x j,s j*e x+c j≤s (f x)*e x+c (f x))
    (x y : X) (hxy : e x<e y) : s (f x)≤s (f y) := by
  by_contra! h
  exact affine_no_cross (e x) (e y) (s (f y)) (s (f x)) (c (f y)) (c (f x))
    hxy h (hopt x (f y)) (hopt y (f x))

theorem optimal_affine_interval {X I : Type*} (e : X → ℝ) (s c : I → ℝ) (f : X → I)
    (hs : Function.Injective s) (hopt : ∀ x j,s j*e x+c j≤s (f x)*e x+c (f x))
    (x y z : X) (hxy : e x<e y) (hyz : e y<e z) (hxz : f x=f z) : f y=f x := by
  apply hs
  have h1 := optimal_affine_order e s c f hopt x y hxy
  have h2 := optimal_affine_order e s c f hopt y z hyz
  rw [← hxz] at h2
  exact le_antisymm h2 h1

-- Finite price Lagrange lower bound, directly on randomized tree weights.
theorem finite_dual_lower {T I : Type*} [Fintype T] [Fintype I]
    (p a : T → ℝ) (z k v : T → I → ℝ) (B lam : ℝ)
    (hp : ∀ t,0≤p t) (hz : ∀ t i,0≤z t i) (hs : ∀ t,∑ i,z t i=1)
    (hl : 0≤lam) (hB : (∑ t,p t*(∑ i,z t i*k t i))≤B)
    (ha : ∀ t i,a t≤v t i+lam*k t i) :
    (∑ t,p t*a t)-lam*B≤∑ t,p t*(∑ i,z t i*v t i) := by
  have ht (t : T) : a t≤(∑ i,z t i*v t i)+lam*(∑ i,z t i*k t i) := by
    calc
      a t = ∑ i,z t i*a t := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ ∑ i,z t i*(v t i+lam*k t i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ha t i) (hz t i))
      _ = ∑ i,(z t i*v t i+lam*(z t i*k t i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have hh : (∑ t,p t*a t)≤∑ t,p t*((∑ i,z t i*v t i)+lam*(∑ i,z t i*k t i)) :=
    Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (ht t) (hp t))
  have he : (∑ t,p t*((∑ i,z t i*v t i)+lam*(∑ i,z t i*k t i))) =
      (∑ t,p t*(∑ i,z t i*v t i))+lam*(∑ t,p t*(∑ i,z t i*k t i)) := by
    calc
      _ = ∑ t,(p t*(∑ i,z t i*v t i)+lam*(p t*(∑ i,z t i*k t i))) := by
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]
  rw [he] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hB hl]

-- Exact finite-horizon Hellinger upper bound on the actual recursive overlap.
theorem overlap_affinity_upper {X : Type*} [Fintype X] (P Q s : X → ℝ)
    (hP : ∀ x,0≤P x) (hQ : ∀ x,0≤Q x) (hs : ∀ x,0≤s x)
    (hsq : ∀ x,s x*s x=P x*Q x) (n : ℕ) (u v r : ℝ)
    (hu : 0≤u) (hv : 0≤v) (hr : 0≤r) (hrs : r*r=u*v) :
    RC104.overlap P Q n u v≤r*(∑ x,s x)^n := by
  induction n generalizing u v r with
  | zero => simpa [RC104.overlap] using RC98.min_le_root u v r hu hv hr hrs
  | succ n ih =>
    simp only [RC104.overlap,pow_succ]
    calc
      _ ≤ ∑ x,(r*s x)*(∑ y,s y)^n := by
        apply Finset.sum_le_sum
        intro x _
        apply ih _ _ _ (mul_nonneg hu (hP x)) (mul_nonneg hv (hQ x)) (mul_nonneg hr (hs x))
        calc
          (r*s x)*(r*s x) = (r*r)*(s x*s x) := by ring
          _ = (u*P x)*(v*Q x) := by rw [hrs,hsq]; ring
      _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum]; ring

-- Universal binary bridge: squared posterior mean lies between TV squared and TV.
theorem posterior_abs_upper {Y : Type*} [Fintype Y] (w m : Y → ℝ)
    (hw : ∀ y,0≤w y) (hm : ∀ y,|m y|≤1) :
    (∑ y,w y*(m y)^2)≤∑ y,w y*|m y| := by
  apply Finset.sum_le_sum
  intro y _
  have h : (m y)^2≤|m y| := by
    have hh := mul_nonneg (abs_nonneg (m y)) (sub_nonneg.mpr (hm y))
    rw [mul_sub,mul_one,← pow_two,sq_abs] at hh
    linarith
  exact mul_le_mul_of_nonneg_left h (hw y)

theorem posterior_abs_lower {Y : Type*} [Fintype Y] (w m : Y → ℝ)
    (hw : ∀ y,0≤w y) (hs : ∑ y,w y=1) :
    (∑ y,w y*|m y|)^2≤∑ y,w y*(m y)^2 := by
  let a := ∑ y,w y*|m y|
  have hnon : 0≤∑ y,w y*(|m y|-a)^2 :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hw y) (sq_nonneg _))
  have he : (∑ y,w y*(|m y|-a)^2)=(∑ y,w y*(m y)^2)-a^2 := by
    calc
      _ = ∑ y,(w y*(m y)^2-2*a*(w y*|m y|)+w y*a^2) := by
        apply Finset.sum_congr rfl
        intro y _
        have hh : |m y|^2=(m y)^2 := sq_abs _
        nlinarith only [congrArg (fun t : ℝ => w y*t) hh]
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hs,one_mul]
        change (∑ y,w y*(m y)^2)-2*a*a+a^2=(∑ y,w y*(m y)^2)-a^2
        ring
  rw [he] at hnon
  change a^2≤_
  linarith

end RC115
