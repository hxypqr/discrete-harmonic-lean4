import PlanarHarmonic.Multiplier

/-! A weighted local energy estimate and an interior cosine estimate. -/
noncomputable section
namespace PlanarHarmonic.Coercivity
open Real Packet Characters Finset Critical
set_option maxHeartbeats 1800000

def wt (u : ℝ) := exp u/2

def mass (u b : ℝ) := wt u+wt (-u)+wt b+wt (-b)

theorem wt_pos (u : ℝ) : 0 < wt u := by unfold wt;positivity

theorem op_eq (u b : ℝ) (f : Field) (z : Point) :
    op u b f z = wt u*f (z+e₁)+wt (-u)*f (z-e₁)+wt b*f (z+e₂)+wt (-b)*f (z-e₂)-2*f z := by
  simp only [op,symm,skew,wt,cosh_eq,sinh_eq];ring

theorem op_zero {u b : ℝ} {f : Field} (he : Equation u b f) (z : Point) : op u b f z = 0 := by
  rcases z with ⟨i,j⟩
  rw [op_eq]
  simp only [wt,e₁,e₂,Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero]
  linarith [he i j]

def flux (u b : ℝ) (f : Field) (z : Point) :=
  wt u*(f (z+e₁)-f z)^2+wt (-u)*(f (z-e₁)-f z)^2+
  wt b*(f (z+e₂)-f z)^2+wt (-b)*(f (z-e₂)-f z)^2

theorem flux_nonneg (u b : ℝ) (f : Field) (z : Point) : 0 ≤ flux u b f z := by
  unfold flux wt;positivity

theorem flux_eq {u b : ℝ} {f : Field} (he : Equation u b f) (z : Point) :
    flux u b f z = op u b (fun w => (f w)^2) z + (mass u b-2)*(f z)^2 := by
  have hh := op_zero he z
  rw [op_eq] at hh ⊢
  simp only [flux,mass]
  linear_combination -2*f z*hh

theorem dual {R : ℕ} {χ : Field} (hc : Supported R χ) (f : Field) (u b : ℝ) :
    ∑ z ∈ diamond (R+2), χ z * op u b f z =
      ∑ z ∈ diamond (R+2), op (-u) (-b) χ z * f z := by
  have adj (h : Point) (hr : rad h = 1) :
      ∑ z ∈ diamond (R+2), χ z*f (z+h) = ∑ z ∈ diamond (R+2), χ (z-h)*f z := by
    let g := fun z => χ (z-h)*f z
    have h₁ : Supported (R+2) g := by
      intro z hz
      have h' := rad_add (z-h) h
      rw [sub_add_cancel] at h'
      unfold g;rw [hc _ (by omega : R < rad (z-h)),zero_mul]
    have h₂ : Supported (R+2) (fun z => g (z+h)) := by
      intro z hz
      simp [g,hc z (by omega)]
    simpa [g] using shift h h₁ h₂
  have h₁ := adj e₁ rfl
  have h₂ := adj (-e₁) (by decide)
  have h₃ := adj e₂ rfl
  have h₄ := adj (-e₂) (by decide)
  simp only [sub_neg_eq_add,←sub_eq_add_neg] at h₂ h₄
  have left (z : Point) : χ z*op u b f z =
      wt u*(χ z*f (z+e₁))+wt (-u)*(χ z*f (z-e₁))+wt b*(χ z*f (z+e₂))+
        wt (-b)*(χ z*f (z-e₂))-2*(χ z*f z) := by rw [op_eq];ring
  have right (z : Point) : op (-u) (-b) χ z*f z =
      wt u*(χ (z-e₁)*f z)+wt (-u)*(χ (z+e₁)*f z)+wt b*(χ (z-e₂)*f z)+
        wt (-b)*(χ (z+e₂)*f z)-2*(χ z*f z) := by rw [op_eq,neg_neg,neg_neg];ring
  simp only [left,right,sum_add_distrib,sum_sub_distrib,←mul_sum,h₁,h₂,h₃,h₄]

theorem weighted_energy {R : ℕ} {χ f : Field} {u b : ℝ} (hc : Supported R χ)
    (he : Equation u b f) :
    ∑ z ∈ diamond (R+2), χ z * flux u b f z =
      ∑ z ∈ diamond (R+2), (op (-u) (-b) χ z+(mass u b-2)*χ z)*(f z)^2 := by
  simp_rw [flux_eq he,mul_add]
  rw [sum_add_distrib,dual hc]
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun z _ => by ring)

theorem local_energy {R : ℕ} {χ f : Field} {u b K : ℝ} (hc : Supported R χ)
    (he : Equation u b f)
    (hb : ∀ z ∈ diamond (R+2), op (-u) (-b) χ z+(mass u b-2)*χ z ≤ K) :
    ∑ z ∈ diamond (R+2), χ z * flux u b f z ≤ K*∑ z ∈ diamond (R+2), (f z)^2 := by
  rw [weighted_energy hc he,mul_sum]
  exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hb z hz) (sq_nonneg _)

end PlanarHarmonic.Coercivity
