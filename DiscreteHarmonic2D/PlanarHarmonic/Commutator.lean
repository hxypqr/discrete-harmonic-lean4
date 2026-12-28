import PlanarHarmonic.SiteEnergy

/-! Localized estimates from pointwise cutoff data. -/
noncomputable section
namespace PlanarHarmonic.Coercivity
open Real Packet Characters Finset Critical
set_option maxHeartbeats 1650000

theorem four_cs {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (p q r s x y z w : ℝ) :
    (a*p*x+b*q*y+c*r*z+d*s*w)^2 ≤
      (a*p^2+b*q^2+c*r^2+d*s^2)*(a*x^2+b*y^2+c*z^2+d*w^2) := by
  linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p*y-q*x)),
    mul_nonneg (mul_nonneg ha hc) (sq_nonneg (p*z-r*x)),
    mul_nonneg (mul_nonneg ha hd) (sq_nonneg (p*w-s*x)),
    mul_nonneg (mul_nonneg hb hc) (sq_nonneg (q*z-r*y)),
    mul_nonneg (mul_nonneg hb hd) (sq_nonneg (q*w-s*y)),
    mul_nonneg (mul_nonneg hc hd) (sq_nonneg (r*w-s*z))]

theorem product_bound {f : Field} {u b : ℝ} (he : Equation u b f) (χ : Field) (z : Point) :
    (op u b (χ*f) z)^2 ≤
      2*(op u b χ z-(mass u b-2)*χ z)^2*(f z)^2+2*flux u b χ z*flux u b f z := by
  have hp := four_cs (wt_pos u).le (wt_pos (-u)).le (wt_pos b).le (wt_pos (-b)).le
    (χ (z+e₁)-χ z) (χ (z-e₁)-χ z) (χ (z+e₂)-χ z) (χ (z-e₂)-χ z)
    (f (z+e₁)-f z) (f (z-e₁)-f z) (f (z+e₂)-f z) (f (z-e₂)-f z)
  let a := (op u b χ z-(mass u b-2)*χ z)*f z
  let v := op u b (χ*f) z
  have hid : v-a =
      wt u*(χ (z+e₁)-χ z)*(f (z+e₁)-f z) +
      wt (-u)*(χ (z-e₁)-χ z)*(f (z-e₁)-f z) +
      wt b*(χ (z+e₂)-χ z)*(f (z+e₂)-f z) +
      wt (-b)*(χ (z-e₂)-χ z)*(f (z-e₂)-f z) := by
    have hh := op_zero he z
    simp only [v,a,op_eq,mass,Pi.mul_apply] at hh ⊢
    linear_combination χ z*hh
  rw [←hid] at hp
  change (v-a)^2 ≤ flux u b χ z*flux u b f z at hp
  have hv : v^2 ≤ 2*a^2+2*(flux u b χ z*flux u b f z) := by
    linarith only [hp,sq_nonneg (v-2*a)]
  unfold a v at hv
  rw [mul_pow] at hv
  linarith only [hv]

structure Cutoff (u b U V K : ℝ) (r R : ℕ) (χ ξ : Field) : Prop where
  inside : r ≤ R
  first : Supported R χ
  second : Supported R ξ
  flat : ∀ z, rad z ≤ r+1 → χ z = 1
  secondDiff : ∀ z ∈ diamond (R+2), (op u b χ z-(mass u b-2)*χ z)^2 ≤ U
  energy : ∀ z ∈ diamond (R+2), flux u b χ z ≤ V*ξ z
  dualBound : ∀ z ∈ diamond (R+2), op (-u) (-b) ξ z+(mass u b-2)*ξ z ≤ K
  pos : 0 ≤ V

theorem Cutoff.product {χ ξ f : Field} {u b U V K : ℝ} {r R : ℕ}
    (h : Cutoff u b U V K r R χ ξ) (he : Equation u b f) :
    ∑ z ∈ diamond (R+2), (op u b (χ*f) z)^2 ≤
      (2*U+2*V*K)*∑ z ∈ diamond (R+2), (f z)^2 := by
  have aux (z : Point) (hz : z ∈ diamond (R+2)) :
      (op u b (χ*f) z)^2 ≤ 2*U*(f z)^2+2*V*(ξ z*flux u b f z) := by
    apply (product_bound he χ z).trans
    linarith only [mul_le_mul_of_nonneg_right (h.secondDiff z hz) (sq_nonneg (f z)),
      mul_le_mul_of_nonneg_right (h.energy z hz) (flux_nonneg u b f z)]
  apply (sum_le_sum aux).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum,add_mul,mul_assoc (2*V)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (local_energy h.second he h.dualBound)
    (mul_nonneg (by norm_num) h.pos))

theorem Cutoff.interior {χ ξ f : Field} {u b U V K X Y t w : ℝ} {r R : ℕ}
    (h : Cutoff u b U V K r R χ ξ) (he : Equation u b f)
    (hz : ZeroAt (cosh u) (cosh b) (sinh u) (sinh b) X t Y w) :
    (∑ z ∈ diamond r, (err e₁ X f z)^2) ≤
      (2*U+2*V*K)*∑ z ∈ diamond (R+2), (f z)^2 ∧
    (∑ z ∈ diamond r, (err e₂ Y f z)^2) ≤
      (2*U+2*V*K)*∑ z ∈ diamond (R+2), (f z)^2 := by
  have hs : Supported R (χ*f) := by
    intro z hz'
    simp [h.first z hz']
  have aux (j : Point) (hj : rad j=1) (x : ℝ) :
      (∑ z ∈ diamond r, (err j x f z)^2) ≤
        ∑ z ∈ diamond (R+2), (err j x (χ*f) z)^2 := by
    have hsub : diamond r ⊆ diamond (R+2) := by
      intro z hz'
      rw [mem_diamond] at hz' ⊢
      exact hz'.trans (h.inside.trans (by omega))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => sq_nonneg _))
    apply le_of_eq
    refine sum_congr rfl ?_
    intro z hz'
    rw [mem_diamond] at hz'
    simp only [err,Pi.mul_apply,h.flat z (by omega),
      h.flat (z+j) ((rad_add z j).trans (by omega)),
      h.flat (z-j) ((rad_sub z j).trans (by omega)),one_mul]
  obtain ⟨h₁,h₂⟩ := multiplier hs hz
  exact ⟨((aux e₁ rfl X).trans h₁).trans (h.product he),
    ((aux e₂ rfl Y).trans h₂).trans (h.product he)⟩

end PlanarHarmonic.Coercivity
