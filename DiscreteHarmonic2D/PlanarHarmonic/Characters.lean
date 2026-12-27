import Mathlib

/-! Real characters of the planar tilted Laplacian. An exact Jacobian
identity controls the degeneracy, including a vanishing slope component.
Represent a character by two unit vectors (x,u) and (y,v). -/
noncomputable section
namespace PlanarHarmonic.Characters
open Real
set_option maxHeartbeats 900000
structure Tilt (A B S T : ℝ) : Prop where
  a : 1 ≤ A
  b : 1 ≤ B
  l : A ^ 2 - S ^ 2 = 1
  r : B ^ 2 - T ^ 2 = 1

structure ZeroAt (A B S T x u y v : ℝ) : Prop where
  circle₁ : x ^ 2 + u ^ 2 = 1
  circle₂ : y ^ 2 + v ^ 2 = 1
  re : A * x + B * y = 2
  im : S * u + T * v = 0

def jac (A B S T x u y v : ℝ) := A*u*T*y - B*v*S*x

variable {A B S T x u y v : ℝ}

theorem ZeroAt.cosines (p : Tilt A B S T) (z : ZeroAt A B S T x u y v) :
    x-y = A-B ∧ (A+B)*x = 2+B*(A-B) ∧ (A+B)*y = 2-A*(A-B) := by
  have hx : (A-x)^2 = (A*x-1)^2 + (S*u)^2 := by
    linear_combination -(u^2) * (-p.l) - (A^2-1) * z.circle₁
  have hy : (B-y)^2 = (B*y-1)^2 + (T*v)^2 := by
    linear_combination (v^2) * p.r - (B^2-1) * z.circle₂
  have hxy : (A-x)^2 = (B-y)^2 := by
    rw [hx,hy,show A*x-1 = -(B*y-1) by linarith [z.re],
      show S*u = -(T*v) by linarith [z.im],neg_sq,neg_sq]
  have h₁ : 0 ≤ A-x := by nlinarith [p.a,z.circle₁,sq_nonneg u]
  have h₂ : 0 ≤ B-y := by nlinarith [p.b,z.circle₂,sq_nonneg v]
  have d : x-y=A-B := by nlinarith [sq_eq_sq₀ h₁ h₂ |>.mp hxy]
  refine ⟨d,?_,?_⟩
  · linear_combination z.re + B * d
  · linear_combination z.re - A * d

theorem ZeroAt.sines (p : Tilt A B S T) (z : ZeroAt A B S T x u y v) :
    ((A+B)*u)^2 = T^2 * (4-(A-B)^2) ∧ ((A+B)*v)^2 = S^2 * (4-(A-B)^2) := by
  obtain ⟨_,hx,hy⟩ := z.cosines p
  constructor
  · linear_combination (A+B)^2 * z.circle₁ - ((A+B)*x + (2+B*(A-B))) * hx +
      (4-(A-B)^2) * p.r
  · linear_combination (A+B)^2 * z.circle₂ - ((A+B)*y + (2-A*(A-B))) * hy +
      (4-(A-B)^2) * p.l

theorem ZeroAt.jacobian (p : Tilt A B S T) (z : ZeroAt A B S T x u y v) :
    ((A+B)*jac A B S T x u y v)^2 =
      (S^2+T^2)^2 * (4-(A-B)^2) := by
  obtain ⟨d,_,_⟩ := z.cosines p
  have hW : A*T^2*y+B*S^2*x = S^2+T^2 := by
    linear_combination (1-B*x)*p.l + (1-A*y)*p.r + (A*B-1)*z.re + (A-B)*d
  have h₁ : jac A B S T x u y v * T = u * (S^2+T^2) := by
    unfold jac
    linear_combination u*hW - B*S*x*z.im
  have h₂ : jac A B S T x u y v * S = -v * (S^2+T^2) := by
    unfold jac
    linear_combination -v*hW + A*T*y*z.im
  obtain ⟨hu,hv⟩ := z.sines p
  by_cases ht : T = 0
  · by_cases hs : S = 0
    · simp [jac,ht,hs]
    apply mul_right_cancel₀ (pow_ne_zero 2 hs)
    rw [← mul_pow,mul_assoc,h₂]
    rw [show (A+B)*(-v*(S^2+T^2)) = -((A+B)*v)*(S^2+T^2) by ring,
      mul_pow,neg_sq,hv]
    ring
  · apply mul_right_cancel₀ (pow_ne_zero 2 ht)
    rw [← mul_pow,mul_assoc,h₁,← mul_assoc,mul_pow,hu]
    ring

theorem ZeroAt.critical (p : Tilt A B S T) (z : ZeroAt A B S T x u y v)
    (hn : S ^ 2 + T ^ 2 ≠ 0) :
    |A-B| ≤ 2 ∧ (jac A B S T x u y v = 0 ↔ |A-B| = 2) := by
  have h := z.jacobian p
  have hpos : 0 < (S^2+T^2)^2 := sq_pos_of_ne_zero hn
  have hq : 0 ≤ 4 - (A-B)^2 := nonneg_of_mul_nonneg_right
    (h ▸ (sq_nonneg ((A+B)*jac A B S T x u y v))) hpos
  have hp : 0 < A+B := by linarith [p.a,p.b]
  refine ⟨abs_le.mpr ⟨by nlinarith,by nlinarith⟩,?_⟩
  constructor
  · intro he
    rw [he,mul_zero,zero_pow (by decide)] at h
    have hd := (mul_eq_zero.mp h.symm).resolve_left hpos.ne'
    nlinarith [sq_abs (A-B),abs_nonneg (A-B)]
  · intro he
    have hd : 4 - (A-B)^2 = 0 := by nlinarith [sq_abs (A-B)]
    rw [hd,mul_zero] at h
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp h)).resolve_left hp.ne'

theorem construct (p : Tilt A B S T) (h : |A-B| ≤ 2) :
    ∃ x u y v, ZeroAt A B S T x u y v := by
  have ha : 0 < A+B := by linarith [p.a,p.b]
  let d := √(4-(A-B)^2)
  have hd : d^2 = 4-(A-B)^2 := Real.sq_sqrt (by nlinarith [abs_nonneg (A-B),sq_abs (A-B)])
  refine ⟨(2+B*(A-B))/(A+B),T*d/(A+B),(2-A*(A-B))/(A+B),-S*d/(A+B),?_⟩
  constructor
  · field_simp
    rw [hd]
    linear_combination -(4-(A-B)^2)*p.r
  · field_simp
    rw [hd]
    linear_combination -(4-(A-B)^2)*p.l
  · field_simp;ring
  · field_simp;ring

theorem pair {x' u' y' v' : ℝ} (p : Tilt A B S T)
    (z : ZeroAt A B S T x u y v) (z' : ZeroAt A B S T x' u' y' v') :
    x' = x ∧ y' = y ∧ ((u'=u ∧ v'=v) ∨ (u'= -u ∧ v'= -v)) := by
  have ha : 0 < A+B := by linarith [p.a,p.b]
  have hx : x'=x := mul_left_cancel₀ ha.ne'
    ((z'.cosines p).2.1.trans (z.cosines p).2.1.symm)
  have hy : y'=y := mul_left_cancel₀ ha.ne'
    ((z'.cosines p).2.2.trans (z.cosines p).2.2.symm)
  subst x';subst y'
  refine ⟨rfl,rfl,?_⟩
  by_cases ht : T = 0
  · have hu : u = 0 := by
      have h := (z.sines p).1
      rw [ht,zero_pow (by decide),zero_mul] at h
      exact (mul_eq_zero.mp (sq_eq_zero_iff.mp h)).resolve_left ha.ne'
    have hu' : u' = 0 := by nlinarith [z.circle₁,z'.circle₁]
    have ev : v'^2 = v^2 := by linarith [z.circle₂,z'.circle₂]
    simpa [hu,hu'] using sq_eq_sq_iff_eq_or_eq_neg.mp ev
  · have eu : u'^2 = u^2 := by linarith [z.circle₁,z'.circle₁]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eu with e|e
    · exact Or.inl ⟨e,mul_left_cancel₀ ht (by have h := z'.im; rw [e] at h; linarith [z.im])⟩
    · right
      refine ⟨e,mul_left_cancel₀ ht ?_⟩
      have h := z'.im
      rw [e] at h
      linarith [z.im]

theorem of_hyperbolic (p q : ℝ) :
    Tilt (cosh p) (cosh q) (sinh p) (sinh q) :=
  ⟨Real.one_le_cosh _,Real.one_le_cosh _,Real.cosh_sq_sub_sinh_sq _,
    Real.cosh_sq_sub_sinh_sq _⟩

theorem real_torus_jacobian {p q a b : ℝ}
    (hr : cosh p * cos a + cosh q * cos b = 2)
    (hi : sinh p * sin a + sinh q * sin b = 0) :
    ((cosh p+cosh q)*jac (cosh p) (cosh q) (sinh p) (sinh q)
      (cos a) (sin a) (cos b) (sin b))^2 =
        (sinh p ^2 + sinh q ^2)^2 * (4-(cosh p-cosh q)^2) :=
  ZeroAt.jacobian (of_hyperbolic p q) ⟨Real.cos_sq_add_sin_sq _,
    Real.cos_sq_add_sin_sq _,hr,hi⟩

end PlanarHarmonic.Characters
