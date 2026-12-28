import PlanarHarmonic.SumSquares

/-! The uniform multiplier estimate with constant one, via a local square identity. -/
noncomputable section
namespace PlanarHarmonic.Coercivity
open Real Packet Characters Finset
set_option maxHeartbeats 1400000

def op (u b : ℝ) (f : Field) (z : Point) :=
  symm (cosh u) (cosh b) (f z) (f (z+e₁)) (f (z-e₁)) (f (z+e₂)) (f (z-e₂)) +
  skew (sinh u) (sinh b) (f (z+e₁)) (f (z-e₁)) (f (z+e₂)) (f (z-e₂))

theorem split_bound {R : ℕ} {f : Field} (hf : Supported R f) (u b : ℝ) :
    (∑ z ∈ diamond (R+2), (symm (cosh u) (cosh b) (f z) (f (z+e₁)) (f (z-e₁))
      (f (z+e₂)) (f (z-e₂)))^2) ≤ ∑ z ∈ diamond (R+2), (op u b f z)^2 ∧
    (∑ z ∈ diamond (R+2), (distMode (cosh u) (cosh b) (f z) (f (z+e₁)) (f (z-e₁))
      (f (z+e₂)) (f (z-e₂)))^2) ≤ ∑ z ∈ diamond (R+2), (op u b f z)^2 := by
  obtain ⟨ha,hb,hc⟩ := square_parameters u b
  have h₁ := identity1 hf (of_hyperbolic u b) ha hb hc
  have h₂ := identity2 hf (A:=cosh u) (B:=cosh b) (S:=sinh u) (T:=sinh b)
  simp only [add_zero,←sub_eq_add_neg,←mul_sum,sum_sub_distrib] at h₁ h₂
  have aux (P Q Z : Field)
      (h : 4*((∑ z ∈ diamond (R+2), (P z)^2) -
        (∑ z ∈ diamond (R+2), (Q z)^2) - (∑ z ∈ diamond (R+2), (Z z)^2)) = 0) :
      (∑ z ∈ diamond (R+2), (Q z)^2) ≤ ∑ z ∈ diamond (R+2), (P z)^2 := by
    linarith only [h,sum_nonneg (s:=diamond (R+2)) (f:=fun z => (Z z)^2)
      (fun i _ => sq_nonneg _)]
  exact ⟨aux (op u b f) _ _ h₂,aux (op u b f) _ _ h₁⟩

theorem convex {A B x y p : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B)
    (he : (A+B)*x = y+B*p) :
    (A+B)*x^2 ≤ y^2+B*p^2 := by
  have hv := mul_nonneg (show 0 ≤ B by linarith) (sq_nonneg (p-x))
  linarith only [sq_nonneg (y-x),hv,mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg x),
    congrArg (fun z => x*z) he]

theorem multiplier {R : ℕ} {f : Field} (hf : Supported R f) {u b X Y t w : ℝ}
    (hz : ZeroAt (cosh u) (cosh b) (sinh u) (sinh b) X t Y w) :
    (∑ z ∈ diamond (R+2), (err e₁ X f z)^2) ≤ ∑ z ∈ diamond (R+2), (op u b f z)^2 ∧
    (∑ z ∈ diamond (R+2), (err e₂ Y f z)^2) ≤ ∑ z ∈ diamond (R+2), (op u b f z)^2 := by
  let P : Field := fun z => symm (cosh u) (cosh b) (f z) (f (z+e₁)) (f (z-e₁))
    (f (z+e₂)) (f (z-e₂))
  let Q : Field := fun z => distMode (cosh u) (cosh b) (f z) (f (z+e₁)) (f (z-e₁))
    (f (z+e₂)) (f (z-e₂))
  obtain ⟨h₁,h₂⟩ := split_bound hf u b
  have aux (A B : ℝ) (ha : 1 ≤ A) (hb : 1 ≤ B) (g : Field)
      (he : ∀ z, (A+B)*(g z)^2 ≤ (P z)^2+B*(Q z)^2) :
      (∑ z ∈ diamond (R+2), (g z)^2) ≤ ∑ z ∈ diamond (R+2), (op u b f z)^2 := by
    have hv := sum_le_sum (s:=diamond (R+2)) (fun z _ => he z)
    rw [←mul_sum,sum_add_distrib,←mul_sum] at hv
    apply (mul_le_mul_iff_right₀ (show 0<A+B by linarith)).mp
    apply hv.trans
    rw [add_mul]
    exact add_le_add (h₁.trans (le_mul_of_one_le_left (by positivity) ha))
      (mul_le_mul_of_nonneg_left h₂ (by linarith))
  obtain ⟨_,hx,hy⟩ := hz.cosines (of_hyperbolic u b)
  constructor
  · apply aux _ _ (one_le_cosh u) (one_le_cosh b)
    intro z
    apply convex (one_le_cosh u) (one_le_cosh b)
    unfold err P Q symm distMode
    linear_combination -f z*hx
  · apply aux _ _ (one_le_cosh b) (one_le_cosh u)
    intro z
    rw [←neg_sq (Q z)]
    apply convex (one_le_cosh b) (one_le_cosh u)
    unfold err P Q symm distMode
    linear_combination -f z*hy

end PlanarHarmonic.Coercivity
