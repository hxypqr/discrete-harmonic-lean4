import PlanarHarmonic.Characters

/-! # Uniform real-symbol estimates for the missing packet problem
No separation from the real-character curve enters these estimates.
-/
noncomputable section
namespace PlanarHarmonic.Characters
open Real
set_option maxHeartbeats 900000

private theorem reverse_sq {a b c d s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s^2 = a^2+b^2) (k : t^2 = c^2+d^2) :
    (s-t)^2 ≤ (a+c)^2+(b+d)^2 := by
  have h₁ : -(s*t) ≤ a*c+b*d := by
    have he : (a*c+b*d)^2 + (a*d-b*c)^2 = (s*t)^2 := by
      rw [mul_pow,h,k];ring
    nlinarith only [he,mul_nonneg hs ht,sq_nonneg (a*d-b*c)]
  linarith only [h₁,h,k]

/-- For the full symbol P/2, not just at its zeros, the difference of
the two cosines is controlled by the symbol with constant one. -/
theorem difference_symbol {A B S T x u y v : ℝ}
    (p : Tilt A B S T) (hx : x^2+u^2=1) (hy : y^2+v^2=1) :
    (x-y-(A-B))^2 ≤ (A*x+B*y-2)^2 + (S*u+T*v)^2 := by
  have h₁ : (A-x)^2 = (A*x-1)^2 + (S*u)^2 := by
    linear_combination u^2*p.l - (A^2-1)*hx
  have h₂ : (B-y)^2 = (B*y-1)^2 + (T*v)^2 := by
    linear_combination v^2*p.r - (B^2-1)*hy
  have h₃ : 0 ≤ A-x := by nlinarith [p.a,sq_nonneg u]
  have h₄ : 0 ≤ B-y := by nlinarith [p.b,sq_nonneg v]
  linarith only [reverse_sq h₃ h₄ h₁ h₂]

/-- All four character parameters are retained. Neither a lower bound
on the nonzero tilt nor a division by either sine is necessary. -/
theorem cosine_coercive {A B S T x u y v X U Y V : ℝ}
    (p : Tilt A B S T) (z : ZeroAt A B S T X U Y V)
    (hx : x^2+u^2=1) (hy : y^2+v^2=1) :
    (x-X)^2 ≤ (A*x+B*y-2)^2 + (S*u+T*v)^2 ∧
    (y-Y)^2 ≤ (A*x+B*y-2)^2 + (S*u+T*v)^2 := by
  let r := √((A*x+B*y-2)^2 + (S*u+T*v)^2)
  have hr : 0 ≤ r := sqrt_nonneg _
  have he : r^2 = (A*x+B*y-2)^2 + (S*u+T*v)^2 :=
    sq_sqrt (by positivity)
  have hr' : |A*x+B*y-2| ≤ r := by
    apply le_of_sq_le_sq _ hr
    rw [sq_abs,he];exact le_add_of_nonneg_right (sq_nonneg _)
  have hd : |x-y-(A-B)| ≤ r := by
    apply le_of_sq_le_sq _ hr
    rw [sq_abs,he];exact difference_symbol p hx hy
  have ha : 0 ≤ A := by linarith [p.a]
  have hb : 0 ≤ B := by linarith [p.b]
  have hab : 0 < A+B := by linarith [p.a,p.b]
  obtain ⟨_,h₁,h₂⟩ := z.cosines p
  have hv : |(A+B)*(x-X)| ≤ (A+B)*r := by
    rw [show (A+B)*(x-X) = (A*x+B*y-2) + B*(x-y-(A-B)) by linear_combination -h₁]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hb]
    linarith only [hr',mul_le_mul_of_nonneg_left hd hb,
      mul_le_mul_of_nonneg_right p.a hr]
  have hw : |(A+B)*(y-Y)| ≤ (A+B)*r := by
    rw [show (A+B)*(y-Y) = (A*x+B*y-2) - A*(x-y-(A-B)) by linear_combination -h₂]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg ha]
    linarith only [hr',mul_le_mul_of_nonneg_left hd ha,
      mul_le_mul_of_nonneg_right p.b hr]
  rw [abs_mul,abs_of_pos hab,mul_le_mul_iff_right₀ hab] at hv hw
  rw [←he,←sq_abs (x-X),←sq_abs (y-Y)]
  exact ⟨pow_le_pow_left₀ (abs_nonneg _) hv _,pow_le_pow_left₀ (abs_nonneg _) hw _⟩

end PlanarHarmonic.Characters
