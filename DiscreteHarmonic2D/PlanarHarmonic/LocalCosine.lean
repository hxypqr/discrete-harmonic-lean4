import PlanarHarmonic.Smooth
import PlanarHarmonic.Commutator

/-! An explicit local bound in terms of the tilt and the width of the collar. -/
noncomputable section
namespace PlanarHarmonic.Coercivity
open Real Packet Characters Finset Critical
set_option maxHeartbeats 1500000

def cost (u b d : ℝ) :=
  (cosh u+cosh b)*(3280*d^2)+(|sinh u|+|sinh b|)*(3280*d)

theorem m_eq (u b : ℝ) : mass u b = cosh u + cosh b := by
  unfold mass wt;rw [cosh_eq,cosh_eq];ring

theorem smooth_op {χ : Field} {d : ℝ} (hs : Smooth d 3280 χ) (u b : ℝ) (z : Point) :
    |op u b χ z-(mass u b-2)*χ z| ≤ cost u b d := by
  have aux (h : Point) (hh : Axis h) (a : ℝ) :
      |cosh a*((χ (z+h)+χ (z-h))/2-χ z) + sinh a*((χ (z+h)-χ (z-h))/2)| ≤
        cosh a*(3280*d^2)+|sinh a| *(3280*d) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (cosh_pos a)]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (cosh_pos a).le
      have hv := hs.second z h hh
      rw [abs_le] at hv ⊢
      constructor <;> linarith
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have h₁ := hs.first z h hh
      have h₂ := hs.first z (-h) hh.neg
      rw [←sub_eq_add_neg] at h₂
      rw [abs_le] at h₁ h₂ ⊢
      constructor <;> linarith
  have h := (abs_add_le _ _).trans (add_le_add (aux e₁ (.inl rfl) u) (aux e₂ (.inr (.inl rfl)) b))
  rw [m_eq]
  unfold op symm skew cost
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem smooth_flux {χ : Field} {d : ℝ} (hs : Smooth d 3280 χ) (u b : ℝ) (z : Point) :
    flux u b χ z ≤ mass u b*(3280*d)^2 := by
  have aux (h : Point) (hh : Axis h) (a : ℝ) :
      wt a*(χ (z+h)-χ z)^2 ≤ wt a*(3280*d)^2 := by
    apply mul_le_mul_of_nonneg_left _ (wt_pos _).le
    rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hs.first z h hh) _
  have h₁ := aux (-e₁) (.inr (.inr (.inl rfl))) (-u)
  have h₂ := aux (-e₂) (.inr (.inr (.inr rfl))) (-b)
  rw [←sub_eq_add_neg] at h₁ h₂
  unfold flux mass
  linarith only [aux e₁ (.inl rfl) u,h₁,aux e₂ (.inr (.inl rfl)) b,h₂]

def localFactor (u b d : ℝ) :=
  2*(cost u b d)^2+2*(mass u b*(3280*d)^2)*(cost u b d+2*(mass u b-2))

theorem local_estimate {f : Field} {u b X Y t w : ℝ} (r n : ℕ) (hn : 0 < n)
    (he : Equation u b f) (hz : ZeroAt (cosh u) (cosh b) (sinh u) (sinh b) X t Y w) :
    (∑ z ∈ diamond r, (err e₁ X f z)^2) ≤
      localFactor u b (1/n)*∑ z ∈ diamond (r+4*n+4), (f z)^2 ∧
    (∑ z ∈ diamond r, (err e₂ Y f z)^2) ≤
      localFactor u b (1/n)*∑ z ∈ diamond (r+4*n+4), (f z)^2 := by
  let d := 1/(n:ℝ)
  obtain ⟨χ,hχ,h₁,h₂⟩ := cutoff_exists (r+1) n hn
  obtain ⟨ξ,hξ,h₃,h₄⟩ := cutoff_exists (r+2*n+2) n hn
  have hp : 0 < mass u b := by unfold mass wt;positivity
  have hc : Cutoff u b ((cost u b d)^2) (mass u b*(3280*d)^2)
      (cost u b d+2*(mass u b-2)) r (r+4*n+2) χ ξ := by
    refine ⟨by omega,fun z hh => h₂ z (by omega),fun z hh => h₄ z (by omega),h₁,?_,?_,?_,by positivity⟩
    · intro z _
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (smooth_op hχ u b z) _
    · intro z _
      by_cases h : rad z ≤ r+2*n+2
      · rw [h₃ z h,mul_one];exact smooth_flux hχ u b z
      have aux (a : Point) (ha : rad a = 1) : χ (z+a) = 0 := by
        have hrad := rad_sub (z+a) a
        rw [add_sub_cancel_right] at hrad
        apply h₂;omega
      have v₁ := aux (-e₁) (by decide)
      have v₂ := aux (-e₂) (by decide)
      rw [←sub_eq_add_neg] at v₁ v₂
      have hf : flux u b χ z = 0 := by simp [flux,h₂ z (by omega),aux e₁ rfl,aux e₂ rfl,v₁,v₂]
      rw [hf]
      exact mul_nonneg (by positivity) (hξ.range z).1
    · intro z _
      have h := (abs_le.mp (smooth_op hξ (-u) (-b) z)).2
      change op (-u) (-b) ξ z-(mass (-u) (-b)-2)*ξ z ≤ cost (-u) (-b) d at h
      rw [show mass (-u) (-b) = mass u b by simp [m_eq],
        show cost (-u) (-b) d = cost u b d by simp [cost]] at h
      have hm : 0 ≤ mass u b-2 := by rw [m_eq];linarith [one_le_cosh u,one_le_cosh b]
      linarith only [h,mul_le_of_le_one_right hm (hξ.range z).2]
  exact hc.interior he hz

end PlanarHarmonic.Coercivity
