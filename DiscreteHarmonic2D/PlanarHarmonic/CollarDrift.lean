import PlanarHarmonic.Patch

/-! The centered drift on the inner diamond from weighted energy. -/
noncomputable section
namespace PlanarHarmonic.Packet
open Real Characters Finset Critical Coercivity
set_option maxHeartbeats 1200000

namespace CollarBounds

theorem drift_flux {u b : ℝ} (hu : |u| ≤ 1120) (f : Field) (z : Point) :
    wt (-1120)*(drift f z)^2 ≤ flux u b f z := by
  have hu₁ : wt (-1120) ≤ wt u := by
    unfold wt;gcongr;exact (abs_le.mp hu).1
  have hu₂ : wt (-1120) ≤ wt (-u) := by
    unfold wt;gcongr;exact (abs_le.mp hu).2
  have h₀ : (drift f z)^2 ≤ (f (z+e₁)-f z)^2 + (f (z-e₁)-f z)^2 := by
    unfold drift
    linarith only [sq_nonneg (f (z+e₁)+f (z-e₁)-2*f z),sq_nonneg (f (z+e₁)-f (z-e₁))]
  apply (mul_le_mul_of_nonneg_left h₀ (wt_pos _).le).trans
  unfold flux
  linarith only [mul_le_mul_of_nonneg_right hu₁ (sq_nonneg (f (z+e₁)-f z)),
    mul_le_mul_of_nonneg_right hu₂ (sq_nonneg (f (z-e₁)-f z)),
    mul_nonneg (wt_pos b).le (sq_nonneg (f (z+e₂)-f z)),
    mul_nonneg (wt_pos (-b)).le (sq_nonneg (f (z-e₂)-f z))]

/-- The larger cutoff can be taken directly at s. This needs only a
2n+2 collar, which also fits inside the 4n+4 collar of the cosine estimate. -/
theorem drift_energy {f : Field} {u b : ℝ} (hu : |u| ≤ 1120) (he : Equation u b f)
    (s n : ℕ) (hn : 0 < n) :
    wt (-1120)*sqMass (drift f) s ≤
      (cost u b (1/n)+2*(mass u b-2))*sqMass f (s+2*n+2) := by
  obtain ⟨ξ,hξ,ha,hb⟩ := cutoff_exists s n hn
  have hs : Supported (s+2*n) ξ := fun z hz => hb z hz.le
  have hK (z : Point) (_hz : z ∈ diamond (s+2*n+2)) :
      op (-u) (-b) ξ z+(mass u b-2)*ξ z ≤ cost u b (1/n)+2*(mass u b-2) := by
    have h := (abs_le.mp (smooth_op hξ (-u) (-b) z)).2
    rw [show mass (-u) (-b) = mass u b by simp [m_eq],
      show cost (-u) (-b) (1/n) = cost u b (1/n) by simp [cost]] at h
    have hm : 0 ≤ mass u b-2 := by rw [m_eq];linarith [one_le_cosh u,one_le_cosh b]
    linarith only [h,mul_le_of_le_one_right hm (hξ.range z).2]
  have hsub : diamond s ⊆ diamond (s+2*n+2) := by
    intro z hz
    rw [mem_diamond] at hz ⊢
    omega
  unfold sqMass
  apply le_trans _ (local_energy hs he hK)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
    (fun z _ _ => mul_nonneg (hξ.range z).1 (flux_nonneg u b f z)))
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  rw [ha z ((mem_diamond _ _).mp hz),one_mul]
  exact drift_flux hu f z

theorem enlarge_squared {s S : ℕ} {f : Field} {A B : ℝ}
    (h : s ≤ S) (ha : A ≤ B) (hb : 0 ≤ B) :
    A*sqMass f s ≤ B*sqMass f S := by
  unfold sqMass
  apply (mul_le_mul_of_nonneg_right ha (by positivity :
    0 ≤ ∑ z ∈ diamond s, (f z)^2)).trans
  apply mul_le_mul_of_nonneg_left _ hb
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => sq_nonneg _)
  intro z hz
  rw [mem_diamond] at hz ⊢
  exact hz.trans h

end CollarBounds
end PlanarHarmonic.Packet
