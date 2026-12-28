import PlanarHarmonic.Propagation

noncomputable section
namespace PlanarHarmonic.Packet
open Real Characters Critical
set_option maxHeartbeats 1200000

theorem linear_form {g : Field} {u b X Y t w : ℝ} (he : Equation u b g)
    (hz : ZeroAt (cosh u) (cosh b) (sinh u) (sinh b) X t Y w) (z : Point) :
    cosh u * err e₁ X g z + cosh b * err e₂ Y g z +
      sinh u * drift g z + sinh b * ((g (z+e₂)-g (z-e₂))/2) = 0 := by
  have hr := hz.re
  have ha : exp u * g (z+e₁) + exp (-u)*g (z-e₁) + exp b*g (z+e₂) +
      exp (-b)*g (z-e₂) = 4*g z := by
    rcases z with ⟨i,j⟩
    simpa [e₁,e₂,Prod.mk_add_mk,Prod.mk_sub_mk] using he i j
  simp only [err,drift,cosh_eq,sinh_eq] at hr ⊢
  linear_combination ha/2 - g z*hr

theorem drift_eq {g : Field} {u b : ℝ} (he : Equation u b g) : Equation u b (drift g) := by
  intro i j
  simp only [drift,e₁,Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero]
  rw [add_sub_cancel_right,sub_add_cancel]
  have h₁ := he (i+1) j
  have h₂ := he (i-1) j
  rw [add_sub_cancel_right] at h₁
  rw [sub_add_cancel] at h₂
  linarith

theorem vertical {g : Field} {u b X Y t w H M : ℝ} {z : Point}
    (he : Equation u b g) (hz : ZeroAt (cosh u) (cosh b) (sinh u) (sinh b) X t Y w)
    (ht : 0 < |t|) (ht' : |t| ≤ 1) (hb : |t| ≤ |sinh b|)
    (hu : cosh u ≤ H) (hv : cosh b ≤ H) (hm : 0 ≤ M)
    (hx : |err e₁ X g z| ≤ |t| *M) (hy : |err e₂ Y g z| ≤ |t| *M) :
    |g (z+e₂)-(Y*g z+w*(drift g z/t))| ≤ (1+2*H)*M := by
  have h₀ := abs_pos.mp ht
  have hH : 0 ≤ H := (cosh_pos _).le.trans hu
  have aux : |(g (z+e₂)-g (z-e₂))/2-w*(drift g z/t)| ≤ 2*H*M := by
    apply (mul_le_mul_iff_right₀ (ht.trans_le hb)).mp
    rw [←abs_mul]
    have hi : sinh b*((g (z+e₂)-g (z-e₂))/2-w*(drift g z/t)) =
        -(cosh u*err e₁ X g z + cosh b*err e₂ Y g z) := by
      rw [mul_sub,←mul_assoc,show sinh b*w = -(sinh u*t) by linarith [hz.im],
        show -(sinh u*t)*(drift g z/t) = -(sinh u*drift g z) by field_simp]
      linarith [linear_form he hz z]
    rw [hi,abs_neg]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (cosh_pos u),abs_of_pos (cosh_pos b)]
    have h₁ := mul_le_mul hu hx (abs_nonneg _) hH
    have h₂ := mul_le_mul hv hy (abs_nonneg _) hH
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hb (mul_nonneg hH hm)]
  have h₁ := (abs_add_le _ _).trans (add_le_add hy aux)
  rw [show g (z+e₂)-(Y*g z+w*(drift g z/t)) =
    err e₂ Y g z + ((g (z+e₂)-g (z-e₂))/2-w*(drift g z/t)) by unfold err; ring]
  linarith only [h₁,mul_le_mul_of_nonneg_right ht' hm]

theorem drift_control {g : Field} {X t M : ℝ} {z : Point}
    (hz : X^2+t^2 = 1) (hx : |X| ≤ 1)
    (h : |err e₁ X g z| ≤ M) (h₁ : |err e₁ X g (z+e₁)| ≤ M)
    (h₂ : |err e₁ X g (z-e₁)| ≤ M) :
    |drift g (z+e₁) - (X*drift g z-t^2*g z)| ≤ 2*M ∧
    |drift (drift g) z+t^2*g z| ≤ 2*M := by
  have he : |X*err e₁ X g z| ≤ M := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans h
  rw [abs_le] at he h₁ h₂
  simp only [err,drift,add_sub_cancel_right,sub_add_cancel] at *
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [he,h₁,h₂,congrArg (fun r => r*g z) hz]


theorem controlled_step {g : Field} {u b θ ψ H M : ℝ} {z : Point}
    (he : Equation u b g)
    (hz : ZeroAt (cosh u) (cosh b) (sinh u) (sinh b) (cos θ) (sin θ) (cos ψ) (sin ψ))
    (ht : 0 < |sin θ|) (hb : |sin θ| ≤ |sinh b|) (hw : |sin ψ| ≤ |sin θ|)
    (hu : cosh u ≤ H) (hv : cosh b ≤ H) (hm : 0 ≤ M)
    (h : |err e₁ (cos θ) g z| ≤ |sin θ| *M)
    (h₁ : |err e₁ (cos θ) g (z+e₁)| ≤ |sin θ| *M)
    (h₂ : |err e₁ (cos θ) g (z-e₁)| ≤ |sin θ| *M)
    (hy : |err e₂ (cos ψ) g z| ≤ |sin θ| *M)
    (hx' : |err e₁ (cos θ) (drift g) z| ≤ |sin θ| *(|sin θ| *M))
    (hy' : |err e₂ (cos ψ) (drift g) z| ≤ |sin θ| *(|sin θ| *M)) :
    ∀ k, k=e₁ ∨ k=e₂ → Step g (sin θ) θ ψ ((3+2*H)*M) z k := by
  have hH : 0 ≤ H := (cosh_pos _).le.trans hu
  have ht' := abs_pos.mp ht
  obtain ⟨ha,hb'⟩ := drift_control hz.circle₁ (abs_cos_le_one θ) h h₁ h₂
  intro k hk
  rcases hk with rfl|rfl
  · simp only [Step,phase,e₁,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero]
    constructor
    · rw [mul_div_cancel₀ _ ht',show g (z+(1,0)) - (cos θ*g z+drift g z) = err e₁ (cos θ) g z by
        unfold err drift e₁;ring]
      linarith only [h,hm,mul_nonneg hH hm,mul_le_of_le_one_left hm (abs_sin_le_one θ)]
    · rw [show drift g (z+(1,0))/sin θ - (cos θ*(drift g z/sin θ)-sin θ*g z) =
          (drift g (z+e₁)-(cos θ*drift g z-(sin θ)^2*g z))/sin θ by unfold e₁;field_simp,
        abs_div,div_le_iff₀ ht]
      linarith only [ha,mul_nonneg ht.le hm,mul_nonneg ht.le (mul_nonneg hH hm)]
  · simp only [Step,phase,e₂,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add]
    constructor
    · exact (vertical he hz ht (abs_sin_le_one θ) hb hu hv hm h hy).trans (by linarith)
    · have hy₁ := vertical (drift_eq he) hz ht (abs_sin_le_one θ) hb hu hv
        (mul_nonneg ht.le hm) hx' hy'
      have hy₂ : |(sin ψ/sin θ)*(drift (drift g) z+(sin θ)^2*g z)| ≤ 2*(|sin θ| *M) := by
        rw [abs_mul,abs_div];exact (mul_le_of_le_one_left (abs_nonneg _) (by rwa [div_le_one ht])).trans hb'
      rw [show drift g (z+(0,1))/sin θ - (cos ψ*(drift g z/sin θ)-sin ψ*g z) =
          (drift g (z+e₂)-(cos ψ*drift g z+sin ψ*(drift (drift g) z/sin θ)) +
          (sin ψ/sin θ)*(drift (drift g) z+(sin θ)^2*g z))/sin θ by unfold e₂;field_simp;ring,
        abs_div,div_le_iff₀ ht]
      exact ((abs_add_le _ _).trans (add_le_add hy₁ hy₂)).trans_eq (by ring)

end PlanarHarmonic.Packet
