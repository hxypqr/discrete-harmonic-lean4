import PlanarHarmonic.Local

/-! # Normalization at a lattice contact
The shifted equation holds pointwise for all four neighbors. Four quadrant
witnesses suffice for the directional comparison used by the counting lemma.
-/
noncomputable section
namespace PlanarHarmonic
open Real

def slope (p : ℝ) (s : ℕ) (c y z : Point) :=
  2*(p/(32*s))*dot (y-c) z

def profile (v : Field) (p : ℝ) (s : ℕ) (c y z : Point) :=
  exp (-slope p s c y z) * v (y+z) / |v y|

private lemma slope_split (s : ℕ) (p : ℝ) (c y z : Point) :
    p/(32*s) * (radiusSq (y+z-c) - radiusSq (y-c))
    = slope p s c y z + p/(32*s) * radiusSq z := by
  unfold slope radiusSq dot
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,Int.cast_sub,Int.cast_add]
  ring

theorem profile_bounds {v : Field} {s : ℕ} {p : ℝ} {c y : Point} (h : Touch v s p c y) :
    |profile v p s c y 0| = 1 ∧
      ∀ z, y+z ∈ square (512*s) → |profile v p s c y z| ≤ exp (p/(32*s)*radiusSq z) := by
  constructor
  · simp [profile,slope,dot,abs_div,h.2.1.ne']
  · intro z hz
    have H := mul_le_mul_of_nonneg_left (h.2.2 _ hz) (exp_pos (-slope p s c y z)).le
    rw [slope_split, mul_left_comm,←exp_add,neg_add_cancel_left] at H
    rw [profile,abs_div,abs_abs,abs_mul,abs_of_pos (exp_pos _),div_le_iff₀ h.2.1]
    exact H.trans_eq (mul_comm _ _)

theorem profile_equation {v : Field} (hv : Harmonic v) (s : ℕ) (p : ℝ) (c y z : Point) :
    let g := profile v p s c y
    let q := slope p s c y
    exp (q e₁) * g (z+e₁) + exp (-q e₁) * g (z-e₁) +
      exp (q e₂) * g (z+e₂) + exp (-q e₂) * g (z-e₂) = 4 * g z := by
  let q := slope p s c y
  let g := profile v p s c y
  have plus (a : Point) : exp (q a) * g (z+a) =
      exp (-q z) * v (y+z+a) / |v y| := by
    have he : q a + -q (z+a) = -q z := by
      unfold q slope dot
      simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]
      ring
    change exp (q a) * (exp (-q (z+a)) * v (y+(z+a)) / |v y|) = _
    rw [←mul_div_assoc,←mul_assoc,←exp_add,he,add_assoc y z]
  have minus (a : Point) : exp (-q a) * g (z-a) =
      exp (-q z) * v (y+z-a) / |v y| := by
    have he : -q a + -q (z-a) = -q z := by
      unfold q slope dot
      simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
      ring
    change exp (-q a) * (exp (-q (z-a)) * v (y+(z-a)) / |v y|) = _
    rw [←mul_div_assoc,←mul_assoc,←exp_add,he,add_sub_assoc y z]
  dsimp only
  rw [plus,minus,plus,minus]
  change _ = 4 * (exp (-q z) * v (y+z) / |v y|)
  simp only [div_eq_mul_inv]
  linear_combination exp (-q z) * |v y|⁻¹ * hv (y+z)

private def way (i : ℤ) : Bool := decide (0 ≤ i)

def beyond (L : ℕ) (b : Bool) (x : ℤ) : Prop :=
  if b then 4*(L:ℤ) ≤ x else x ≤ -(4*(L:ℤ))

private theorem way_mul {d z : ℤ} {L : ℕ} (hb : beyond L (way d) z) :
    4*(L:ℝ)*(d.natAbs:ℝ) ≤ (d:ℝ)*z := by
  have he : 4*(L:ℤ)*(d.natAbs:ℤ) ≤ d*z := by
    by_cases hd : 0 ≤ d
    · have h : 4*(L:ℤ) ≤ z := by simpa [beyond,way,hd] using hb
      rw [Int.natCast_natAbs,abs_of_nonneg hd]
      nlinarith [mul_le_mul_of_nonneg_left h hd]
    · have h : z ≤ -(4*(L:ℤ)) := by simpa [beyond,way,hd] using hb
      rw [Int.natCast_natAbs,abs_of_neg (not_le.mp hd)]
      nlinarith [mul_le_mul_of_nonpos_left h (not_le.mp hd).le]
  have h' : ((4*(L:ℤ)*(d.natAbs:ℤ):ℤ):ℝ) ≤ ((d*z:ℤ):ℝ) := Int.cast_le.mpr he
  push_cast at h'
  rw [show (d.natAbs:ℝ) = |(d:ℝ)| by
    rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]]
  exact h'

/-- One quantitative witness in each of the four translated quadrants. -/
theorem spreads_of_four {v : Field} {s K L : ℕ} {p : ℝ} {c y : Point}
    (h : ∀ a b : Bool, ∃ w ∈ square (512*s),
      beyond L a (w-y).1 ∧ beyond L b (w-y).2 ∧
      |v y| * exp (p/(32*s)*(radiusSq (w-c)-radiusSq (y-c)-K*(L:ℝ)^2)) ≤ |v w|) :
    Spreads v s p K L c y := by
  intro d
  obtain ⟨w,hw,h₁,h₂,h₃⟩ := h (way d.1) (way d.2)
  refine ⟨w,hw,?_,h₃⟩
  rw [rad,Nat.cast_add,mul_add,dot]
  exact add_le_add (way_mul h₁) (way_mul h₂)

theorem spreads_of_profile {v : Field} {s K L : ℕ} {p : ℝ} {c y : Point}
    (hp : 0 < p) (hs : 0 < s) (hy : Touch v s p c y)
    (h : ∀ a b : Bool, ∃ z, y+z ∈ square (512*s) ∧
      beyond L a z.1 ∧ beyond L b z.2 ∧ radiusSq z ≤ K*(L:ℝ)^2 ∧
      exp (-(p/(32*s) * (K*(L:ℝ)^2))) ≤ |profile v p s c y z|) :
    Spreads v s p (2*K) L c y := by
  apply spreads_of_four
  intro a b
  obtain ⟨z,hz,h₁,h₂,h₃,h₄⟩ := h a b
  refine ⟨y+z,hz,by simpa using h₁,by simpa using h₂,?_⟩
  rw [profile,abs_div,abs_abs,abs_mul,abs_of_pos (exp_pos _),le_div_iff₀ hy.2.1,
    exp_neg (slope p s c y z),inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_right_comm,
    ←exp_add,mul_comm _ |v y|] at h₄
  refine le_trans ?_ h₄
  apply mul_le_mul_of_nonneg_left _ hy.2.1.le
  rw [exp_le_exp,mul_sub,slope_split,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ p/(32*s) by positivity)]

end PlanarHarmonic
