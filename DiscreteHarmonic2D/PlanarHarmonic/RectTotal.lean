import PlanarHarmonic.Patch

/-! L² bounds on a diamond give L¹ estimates on a rectangular grid.
Each column is counted exactly once, including for translated origins. -/
noncomputable section
namespace PlanarHarmonic.Packet
open Real Characters Critical Finset

def rectSite (z : Point) (p : ℕ × ℕ) := z + p.1 • e₁ + p.2 • e₂

def rectSites (q : ℕ) (z : Point) : Finset Point :=
  ((range q) ×ˢ (range q)).image (rectSite z)

theorem rectSite_coords (z : Point) (p : ℕ × ℕ) :
    rectSite z p = (z.1 + ↑p.1, z.2 + ↑p.2) := by
  ext <;> simp [rectSite,e₁,e₂]

theorem rectSite_injective (z : Point) : Function.Injective (rectSite z) := by
  intro p q he
  simp only [rectSite_coords,Prod.mk.injEq,add_right_inj,Int.ofNat_inj] at he
  exact Prod.ext he.1 he.2

theorem rectSites_card (q : ℕ) (z : Point) : (rectSites q z).card = q^2 := by
  rw [rectSites,card_image_of_injective _ (rectSite_injective z),card_product,
    card_range,sq]

theorem rectSites_subset {R q : ℕ} {z : Point} (hz : rad z + 2*q ≤ R) :
    rectSites q z ⊆ diamond R := by
  intro y hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  rw [mem_range] at hi hj
  rw [mem_diamond,rectSite_coords]
  simp only [rad] at hz ⊢
  omega

theorem rectSites_sum (q : ℕ) (z : Point) (f : Field) :
    ∑ w ∈ rectSites q z, f w =
      ∑ i ∈ range q, ∑ j ∈ range q, f (z+i • e₁+j • e₂) := by
  rw [rectSites,sum_image (rectSite_injective z).injOn,sum_product]
  rfl

theorem rectSites_rectangle (q : ℕ) (z : Point) (g : Field) (t ψ : ℝ) :
    rectangle g t ψ q z =
      ∑ w ∈ rectSites q z, (amp g t w + 2*q*stepCost g t ψ e₂ w) :=
  (rectSites_sum q z (fun w => amp g t w + 2*q*stepCost g t ψ e₂ w)).symm

theorem rect_l1 {R q : ℕ} {z : Point} (hz : rad z + 2*q ≤ R) {f : Field} {U : ℝ}
    (hu : 0 ≤ U) (hf : sqMass f R ≤ U^2) :
    ∑ w ∈ rectSites q z, |f w| ≤ q*U := by
  unfold sqMass at hf
  have hs : ∑ w ∈ rectSites q z, (f w)^2 ≤ U^2 :=
    (sum_le_sum_of_subset_of_nonneg (rectSites_subset hz) (fun w _ _ => sq_nonneg _)).trans hf
  have hcs := sum_mul_sq_le_sq_mul_sq (rectSites q z) (fun _ => (1:ℝ)) (fun w => |f w|)
  simp only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one,rectSites_card,
    Nat.cast_pow] at hcs
  refine le_of_sq_le_sq (hcs.trans ?_) (by positivity)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

/-- Sum the four horizontal and vertical errors and the two errors
for the differentiated field. The latter scale with one extra sine. -/
def price (g : Field) (θ ψ : ℝ) (w : Point) : ℝ :=
  (|err e₁ (cos θ) g w| + |err e₁ (cos θ) g (w+e₁)| +
    |err e₁ (cos θ) g (w-e₁)| + |err e₂ (cos ψ) g w|) / |sin θ| +
  (|err e₁ (cos θ) (drift g) w| +
    |err e₂ (cos ψ) (drift g) w|) / (|sin θ| * |sin θ|)

private theorem charge_six {t : ℝ} (ht : 0 < t) (x y u v a b : ℝ) :
    let M := (|x| + |y| + |u| + |v|) / t + (|a| + |b|) / (t*t)
    0 ≤ M ∧ |x| ≤ t*M ∧ |y| ≤ t*M ∧ |u| ≤ t*M ∧ |v| ≤ t*M ∧
      |a| ≤ t*(t*M) ∧ |b| ≤ t*(t*M) := by
  intro M
  have h₁ : |x| + |y| + |u| + |v| ≤ t*M := by
    rw [mul_comm t,← div_le_iff₀ ht]
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : |a| + |b| ≤ t*(t*M) := by
    rw [←mul_assoc,mul_comm (t*t),← div_le_iff₀ (by positivity : 0 < t*t)]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨by unfold M; positivity,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [h₁,h₂,abs_nonneg x,abs_nonneg y,abs_nonneg u,abs_nonneg v,abs_nonneg a,abs_nonneg b]

theorem cost_le_price {u b θ ψ H : ℝ} {g : Field} (ht : 0 < |sin θ|)
    (hu : cosh u ≤ H) (hb : cosh b ≤ H) (hm : Mode u b θ ψ)
    (he : Equation u b g) (w : Point) :
    stepCost g (sin θ) ψ e₂ w ≤ 2*(3+2*H)*price g θ ψ w := by
  obtain ⟨hp,hx,h₁,h₂,hy,hx',hy'⟩ := charge_six ht
    (err e₁ (cos θ) g w) (err e₁ (cos θ) g (w+e₁))
    (err e₁ (cos θ) g (w-e₁)) (err e₂ (cos ψ) g w)
    (err e₁ (cos θ) (drift g) w) (err e₂ (cos ψ) (drift g) w)
  have hs : Step g (sin θ) θ ψ ((3+2*H)*price g θ ψ w) w e₂ :=
    controlled_step he hm.1 ht hm.2.2 hm.2.1 hu hb hp hx h₁ h₂ hy hx' hy' e₂ (Or.inr rfl)
  have hphase : phase θ ψ e₂ = ψ := by simp [phase,e₂]
  rw [Step,hphase] at hs
  rw [mul_assoc,two_mul]
  exact add_le_add hs.1 hs.2

theorem rect_amp {K θ ψ U : ℝ} {r q : ℕ} {z : Point} {g : Field}
    (ht : 0 < |sin θ|) (hk : 0 ≤ K) (hu : 0 ≤ U)
    (hi : Iterated K θ ψ r g U) (hz : rad z + 2*q ≤ 3*r) :
    ∑ w ∈ rectSites q z, amp g (sin θ) w ≤ (1+K)*q*U := by
  have h₁ := rect_l1 hz hu hi.base
  have h₂ := rect_l1 hz (by positivity : 0 ≤ K*|sin θ| *U) hi.grad
  simp only [amp,abs_div,sum_add_distrib,←sum_div]
  refine (add_le_add h₁ (div_le_div_of_nonneg_right h₂ ht.le)).trans_eq ?_
  field_simp

/-- The factor q/r from Cauchy--Schwarz compensates the scale r⁻¹
in each centered difference. -/
theorem rect_price {K θ ψ U : ℝ} {r q : ℕ} {z : Point} {g : Field}
    (ht : 0 < |sin θ|) (hk : 0 ≤ K) (hu : 0 ≤ U) (hr : 0 < r) (hq : q ≤ r)
    (hi : Iterated K θ ψ r g U) (hz : rad z + 2*q ≤ 3*r) :
    ∑ w ∈ rectSites q z, price g θ ψ w ≤ (4*K + 2*K^2)*U := by
  have h₀ : 0 ≤ K*|sin θ|/r*U := by positivity
  have h₁ : 0 ≤ K*|sin θ|/r*(K*|sin θ| *U) := by positivity
  have hx := rect_l1 hz h₀ hi.x
  have hy := rect_l1 hz h₀ hi.y
  have hp := rect_l1 hz h₀ hi.plus
  have hm := rect_l1 hz h₀ hi.minus
  have hdx := rect_l1 hz h₁ hi.dx
  have hdy := rect_l1 hz h₁ hi.dy
  simp only [price,sum_add_distrib,←sum_div]
  have hmain := add_le_add (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (add_le_add hx hp) hm) hy) ht.le)
    (div_le_div_of_nonneg_right (add_le_add hdx hdy) (mul_nonneg ht.le ht.le))
  apply hmain.trans
  have hqr : (q:ℝ)/r ≤ 1 := (div_le_one (by positivity : 0 < (r:ℝ))).mpr (by exact_mod_cast hq)
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (by positivity) hqr)
  field_simp
  ring

theorem rect_step {u b θ ψ U K H : ℝ} {r q : ℕ} {z : Point} {g : Field}
    (ht : 0 < |sin θ|) (hk : 0 ≤ K) (hu : 0 ≤ U) (hr : 0 < r) (hq : q ≤ r)
    (h₁ : cosh u ≤ H) (h₂ : cosh b ≤ H)
    (hm : Mode u b θ ψ) (he : Equation u b g)
    (hi : Iterated K θ ψ r g U) (hz : rad z + 2*q ≤ 3*r) :
    ∑ w ∈ rectSites q z, stepCost g (sin θ) ψ e₂ w ≤
      2*(3+2*H)*((4*K + 2*K^2)*U) := by
  have hH := (cosh_pos _).trans_le h₁
  have h := sum_le_sum (s := rectSites q z) fun w _ => cost_le_price ht h₁ h₂ hm he w
  rw [← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (rect_price ht hk hu hr hq hi hz) (by positivity))

theorem rect_bound {u b θ ψ U K H : ℝ} {r q : ℕ} {z : Point} {g : Field}
    (ht : 0 < |sin θ|) (hk : 0 ≤ K) (hu : 0 ≤ U) (hr : 0 < r) (hq : q ≤ r)
    (h₁ : cosh u ≤ H) (h₂ : cosh b ≤ H)
    (hm : Mode u b θ ψ) (he : Equation u b g)
    (hi : Iterated K θ ψ r g U) (hz : rad z + 2*q ≤ 3*r) :
    rectangle g (sin θ) ψ q z ≤ (1+K+4*(3+2*H)*(4*K+2*K^2))*q*U := by
  have ha := rect_amp ht hk hu hi hz
  have hs := rect_step ht hk hu hr hq h₁ h₂ hm he hi hz
  rw [rectSites_rectangle,sum_add_distrib,←mul_sum]
  exact (add_le_add ha (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(q:ℝ)))).trans_eq
    (by ring)

theorem rect_total {K : ℝ} (hk : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {u b θ ψ : ℝ} {r : ℕ} {g : Field} {U : ℝ} {z : Point},
      0 < |sin θ| → 1000 ≤ r → 0 ≤ U → |u|+|b| ≤ 1120 → Mode u b θ ψ →
      Equation u b g → Iterated K θ ψ r g U → rad z ≤ 2*r+1 →
      rectangle g (sin θ) ψ (r/4) z ≤ C*(↑(r/4 : ℕ) : ℝ)*U := by
  have hk' := zero_le_one.trans hk
  have hH := cosh_pos 1120
  refine ⟨1+K+4*(3+2*cosh 1120)*(4*K+2*K^2),
    (le_add_of_nonneg_right hk').trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro u b θ ψ r g U z ht hr hu hb hm he hi hz
  have h₁ : cosh u ≤ cosh 1120 := cosh_le_cosh.mpr
    ((le_add_of_nonneg_right (abs_nonneg b)).trans (hb.trans (le_abs_self _)))
  have h₂ : cosh b ≤ cosh 1120 := cosh_le_cosh.mpr
    ((le_add_of_nonneg_left (abs_nonneg u)).trans (hb.trans (le_abs_self _)))
  exact rect_bound ht hk' hu (by omega) (by omega) h₁ h₂ hm he hi (by omega)

end PlanarHarmonic.Packet
