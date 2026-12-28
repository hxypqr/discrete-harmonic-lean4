import PlanarHarmonic.Propagation

noncomputable section
namespace PlanarHarmonic.Packet
open Real Characters Critical
set_option maxHeartbeats 1250000

def Mode (u b θ ψ : ℝ) : Prop :=
  ZeroAt (cosh u) (cosh b) (sinh u) (sinh b) (cos θ) (sin θ) (cos ψ) (sin ψ) ∧
  |sin ψ| ≤ |sin θ| ∧ |sin θ| ≤ |sinh b|

theorem choose_mode {ε u b : ℝ} (he : 0 < ε) (hr : Regular ε u b) (ho : |u| ≤ |b|) :
    ∃ θ ψ : ℝ, Mode u b θ ψ := by
  have ha : |cosh u-cosh b| ≤ 2 := by
    have hh := one_le_cosh ε
    exact abs_le.mpr ⟨by linarith [gap_cos he hr.2],by linarith [gap_cos he hr.1]⟩
  obtain ⟨x,t,y,w,hz⟩ := construct (of_hyperbolic u b) ha
  obtain ⟨θ,rfl,rfl⟩ := circle_angle hz.circle₁
  obtain ⟨ψ,rfl,rfl⟩ := circle_angle hz.circle₂
  have hk := of_hyperbolic u b
  have hp : 2 ≤ cosh u+cosh b := by linarith [hk.a,hk.b]
  have hh : 0 < (cosh u+cosh b)^2 := pow_pos (by linarith) _
  have hd : 0 ≤ 4-(cosh u-cosh b)^2 := by nlinarith [sq_abs (cosh u-cosh b),abs_nonneg (cosh u-cosh b)]
  obtain ⟨h₁,h₂⟩ := hz.sines hk
  rw [mul_pow] at h₁ h₂
  refine ⟨θ,ψ,hz,?_,?_⟩
  · apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    apply (mul_le_mul_iff_right₀ hh).mp
    rw [h₁,h₂]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hk.l,hk.r,cosh_le_cosh.mpr ho,hk.a]) hd
  · apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    apply (mul_le_mul_iff_right₀ hh).mp
    rw [h₁,mul_comm (sinh b ^ 2)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (cosh u-cosh b)]) (sq_nonneg _)

theorem Frozen.swap {g : Field} {L : ℕ} {u b : ℝ}
    (h : Frozen (g ∘ Prod.swap) b u L) : Frozen g u b L := by
  obtain ⟨θ,ψ,A,φ,hz,h⟩ := h
  refine ⟨ψ,θ,A,φ,⟨hz.circle₂,hz.circle₁,by linarith [hz.re],by linarith [hz.im]⟩,?_⟩
  intro z hz'
  have hx := h z.swap (by simpa [and_comm] using hz')
  rw [add_right_comm φ]
  simpa using hx

theorem ordered {C R : ℕ} {ε : ℝ}
    (h : ∀ (u b : ℝ) (g : Field), |u| ≤ |b| → (C:ℝ) ≤ (|u|+|b|)*R →
      |u|+|b| ≤ 1120 → Regular ε u b → Equation u b g → |g 0|=1 →
      (∀ z ∈ square R, |g z| ≤ exp (1/16)) → Frozen g u b (R/C))
    (u b : ℝ) (g : Field) (hc : (C:ℝ) ≤ (|u|+|b|)*R)
    (ht : |u|+|b| ≤ 1120) (hr : Regular ε u b) (he : Equation u b g) (hg : |g 0|=1)
    (hm : ∀ z ∈ square R, |g z| ≤ exp (1/16)) : Frozen g u b (R/C) := by
  rcases le_total |u| |b| with ho|ho
  · exact h u b g ho hc ht hr he hg hm
  apply Frozen.swap
  apply h b u (g ∘ Prod.swap) ho (by rw [add_comm];exact hc) (by linarith)
    ⟨hr.2,hr.1⟩ _ hg
  · intro z hz
    exact hm z.swap (by simpa [and_comm] using hz)
  · intro i j
    simp only [Function.comp_apply,Prod.swap_prod_mk]
    linarith [he j i]

end PlanarHarmonic.Packet
