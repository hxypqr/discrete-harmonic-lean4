import PlanarHarmonic.LocalCosine

/-! Uniform bounds for the constants in the local cosine estimate
and for the centered first difference. -/
noncomputable section
namespace PlanarHarmonic.Packet
open Real Characters Finset Critical Coercivity
set_option maxHeartbeats 1200000

namespace CollarBounds

/-- The sum of the weights is bounded independently of either tilt. -/
theorem mass_cap {u b : ℝ} (ht : |u|+|b| ≤ 1120) :
    mass u b ≤ 2*cosh 1120 := by
  have hu : cosh u ≤ cosh 1120 := cosh_le_cosh.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ)<1120)];linarith [abs_nonneg b])
  have hb : cosh b ≤ cosh 1120 := cosh_le_cosh.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ)<1120)];linarith [abs_nonneg u])
  rw [m_eq];linarith

/-- Recover the two hyperbolic sines from the real mode and the fixed gap.
This also covers a zero first tilt. -/
theorem drift_cap {ε u b θ ψ H : ℝ} (he : 0 < ε) (hr : Regular ε u b)
    (hz : Mode u b θ ψ) (hH : mass u b ≤ H) :
    |sinh u|+|sinh b| ≤ (2*H/√(cosh ε-1))* |sin θ| := by
  have hδ : 0 < √(cosh ε-1) := Real.sqrt_pos.mpr (sub_pos.mpr (one_lt_cosh.mpr he.ne'))
  have hd : cosh ε-1 ≤ 4-(cosh u-cosh b)^2 := by
    have hh : |cosh u-cosh b| ≤ 2-(cosh ε-1) :=
      abs_le.mpr ⟨by linarith [gap_cos he hr.2],gap_cos he hr.1⟩
    nlinarith only [hh,one_le_cosh ε,abs_nonneg (cosh u-cosh b),sq_abs (cosh u-cosh b)]
  have hm : 0 ≤ mass u b := by unfold mass wt;positivity
  have h (a x : ℝ) (hx : |x| ≤ |sin θ|) (hs :
      ((cosh u+cosh b)*x)^2 = sinh a^2 * (4-(cosh u-cosh b)^2)) :
      |sinh a| *√(cosh ε-1) ≤ H* |sin θ| := by
    apply le_trans _ (mul_le_mul hH hx (abs_nonneg _) (hm.trans hH))
    apply le_of_sq_le_sq _ (mul_nonneg hm (abs_nonneg _))
    rw [mul_pow,sq_abs,sq_sqrt (sub_nonneg.mpr (one_le_cosh ε)),mul_pow,sq_abs,←mul_pow,m_eq,hs]
    exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  obtain ⟨h₁,h₂⟩ := hz.1.sines (of_hyperbolic u b)
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
  linarith only [h b _ le_rfl h₁,h u _ hz.2.1 h₂]

theorem mass_excess {u b t J : ℝ} (hs : |sinh u|+|sinh b| ≤ J*t) :
    mass u b-2 ≤ J^2*t^2 := by
  have h₁ := pow_le_pow_left₀ (by positivity) hs 2
  rw [m_eq]
  nlinarith only [h₁,mul_nonneg (abs_nonneg (sinh u)) (abs_nonneg (sinh b)),
    sq_abs (sinh u),sq_abs (sinh b),cosh_sq_sub_sinh_sq u,cosh_sq_sub_sinh_sq b,
    sq_nonneg (cosh u-1),sq_nonneg (cosh b-1),one_le_cosh u,one_le_cosh b]

def costCap (H J : ℝ) := 3280*(H+J)
def energyCap (H J : ℝ) := costCap H J+2*J^2
def factorCap (H J : ℝ) := 2*(costCap H J)^2+2*(H*3280^2)*energyCap H J

theorem cost_cap {u b t J H d : ℝ} (hh : mass u b ≤ H) (hs : |sinh u|+|sinh b| ≤ J*t)
    (hd : 0 ≤ d) (hdt : d ≤ t) :
    cost u b d ≤ costCap H J*t*d := by
  have hp : 0 ≤ H := (by unfold mass wt;positivity : 0 ≤ mass u b).trans hh
  rw [cost,←m_eq,costCap]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg d),
    mul_le_mul_of_nonneg_right hdt (mul_nonneg hp hd),mul_le_mul_of_nonneg_right hs hd]

theorem energy_cap {u b t J H d : ℝ} (hh : mass u b ≤ H) (hs : |sinh u|+|sinh b| ≤ J*t)
    (hJ : 0 ≤ J) (hd : 0 ≤ d) (hdt : d ≤ t) :
    cost u b d+2*(mass u b-2) ≤ energyCap H J*t^2 := by
  have hp : 0 ≤ H := (by unfold mass wt;positivity : 0 ≤ mass u b).trans hh
  have hp' : 0 ≤ costCap H J := by unfold costCap;positivity
  have ht := hd.trans hdt
  rw [energyCap]
  linarith only [cost_cap hh hs hd hdt,mass_excess hs,
    mul_le_mul_of_nonneg_left hdt (mul_nonneg hp' ht)]

theorem factor_cap {u b t J H d : ℝ} (hh : mass u b ≤ H) (hs : |sinh u|+|sinh b| ≤ J*t)
    (hJ : 0 ≤ J) (hd : 0 ≤ d) (hdt : d ≤ t) :
    localFactor u b d ≤ factorCap H J*(t*d)^2 := by
  have hm : 2 ≤ mass u b := by rw [m_eq];linarith [one_le_cosh u,one_le_cosh b]
  have hp : 0 ≤ H := by linarith
  have hc : 0 ≤ cost u b d := by
    unfold cost
    have := cosh_pos u; have := cosh_pos b
    positivity
  have h₁ := pow_le_pow_left₀ hc (cost_cap hh hs hd hdt) 2
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right hh (sq_nonneg (3280*d)))
    (energy_cap hh hs hJ hd hdt) (by linarith) (by positivity)
  rw [localFactor,factorCap]
  linarith only [h₁,h₂]

end CollarBounds
end PlanarHarmonic.Packet
