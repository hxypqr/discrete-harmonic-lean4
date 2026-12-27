import PlanarHarmonic.Energy

/-! # Oscillation on a lattice ball and the bounded Liouville theorem -/
noncomputable section
namespace PlanarHarmonic
open Real

theorem edge {u : Field} (hu : Harmonic u) {h : Point} (hh : h=e₁ ∨ h=e₂)
    {M : ℝ} (hm : 0 ≤ M) {N : ℕ} (hN : 2 ≤ N)
    (hen : Envelope u (N:ℝ)⁻¹ M) (x : Point) :
    N * |u (x+h) - u x| ≤ 4*M * exp (4 + (N:ℝ)⁻¹ * rad x) := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0:ℝ) < N := by linarith
  have hs : 2 * (N:ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_iff₀ hn']; linarith
  have h := energy_bound hu hh (by positivity) hs hen (N^2) x
  have ht : ((N^2:ℕ):ℝ)*(2*(2*(N:ℝ)⁻¹)^2) = 8 := by
    push_cast
    field_simp
    ring
  rw [ht, energy, Nat.cast_pow] at h
  have h' := mul_le_mul_of_nonneg_left (weight_est (show 0 ≤ 2*(N:ℝ)⁻¹ by positivity) x).2
    (show 0 ≤ 4*M^2*exp 8 by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs, mul_pow, ← exp_nat_mul, Nat.cast_ofNat,
    show 2 * (4 + (N:ℝ)⁻¹ * rad x) = 8 + 2*(N:ℝ)⁻¹ * rad x by ring, exp_add]
  nlinarith only [h, h', sq_nonneg (u x)]

/-- A path from the origin to x is obtained by adding or subtracting a
coordinate vector, with each step increasing the taxicab radius. -/
theorem peel {x : Point} (hx : rad x ≠ 0) :
    ∃ y h : Point, (h=e₁ ∨ h=e₂) ∧ rad x = rad y + 1 ∧ (x=y+h ∨ y=x+h) := by
  rcases x with ⟨a,b⟩
  simp only [rad] at hx
  by_cases ha : 0 < a
  · exact ⟨(a-1,b),e₁,.inl rfl, by simp only [rad]; omega,
      .inl (by simp [e₁])⟩
  by_cases ha' : a < 0
  · exact ⟨(a+1,b),e₁,.inl rfl, by simp only [rad]; omega,
      .inr (by simp [e₁])⟩
  by_cases hb : 0 < b
  · exact ⟨(a,b-1),e₂,.inr rfl, by simp only [rad]; omega,
      .inl (by simp [e₂])⟩
  exact ⟨(a,b+1),e₂,.inr rfl, by simp only [rad]; omega,
    .inr (by simp [e₂])⟩

theorem along_path (u : Field) (x y : Point) {C : ℝ}
    (he : ∀ z : Point, rad z ≤ rad y → ∀ h, h=e₁ ∨ h=e₂ →
      |u (x+z+h) - u (x+z)| ≤ C) :
    |u (x+y) - u x| ≤ rad y * C := by
  induction y using WellFounded.induction (measure rad).wf with
  | h y ih =>
    by_cases hy : rad y = 0
    · have hy' : y=0 := by
        simp only [rad] at hy
        apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> omega
      simp [hy']
    obtain ⟨z,h,hh,hz,hstep⟩ := peel hy
    have hl : rad z < rad y := by omega
    have hi := ih z hl (fun w hw => he w (hw.trans hl.le))
    have ha : |u (x+y) - u (x+z)| ≤ C := by
      rcases hstep with hstep|hstep
      · rw [hstep, ←add_assoc]; exact he z hl.le h hh
      · rw [hstep, ←add_assoc, abs_sub_comm]; exact he y le_rfl h hh
    have htri := abs_sub_le (u (x+y)) (u (x+z)) (u x)
    rw [hz, Nat.cast_add_one]
    linarith

theorem oscillation {u : Field} (hu : Harmonic u) {M : ℝ} (hm : 0 ≤ M)
    {N : ℕ} (hN : 2 ≤ N) (hen : Envelope u (N:ℝ)⁻¹ M) (x y : Point) {B : ℝ}
    (hb : (rad x:ℝ)+rad y ≤ N*B) :
    |u (x+y) - u x| ≤ rad y * (4*M*exp (4+B)/(N:ℝ)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  apply along_path
  intro z hz h hh
  rw [le_div_iff₀ hn,mul_comm]
  refine (edge hu hh hm hN hen (x+z)).trans ?_
  gcongr
  rw [inv_mul_le_iff₀ hn]
  exact le_trans (by exact_mod_cast ((rad_add x z).trans (Nat.add_le_add_left hz (rad x)))) hb

theorem Harmonic.constant_of_bounded {u : Field} (hu : Harmonic u) {M : ℝ}
    (h : ∀ x, |u x| ≤ M) : Constant u := by
  have hm := (abs_nonneg _).trans (h 0)
  intro x
  by_contra hx
  have hd := abs_pos.mpr (sub_ne_zero.mpr hx)
  let C := (rad x:ℝ)*(4*M*exp (4 + (rad x:ℝ)))
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 (C / |u x - u 0|))
  obtain ⟨hs,ht⟩ := max_lt_iff.mp hN
  have hr : 2 ≤ N := by exact_mod_cast hs.le
  have hn : (0:ℝ) < N := by linarith
  have hen : Envelope u (N:ℝ)⁻¹ M := fun y =>
    (h y).trans (le_mul_of_one_le_right hm (one_le_exp (by positivity)))
  have H := oscillation hu hm hr hen 0 x (B:=rad x) (by
    rw [rad_zero, Nat.cast_zero, zero_add]
    exact le_mul_of_one_le_left (by positivity) (by linarith))
  rw [zero_add, ←mul_div_assoc, le_div_iff₀ hn] at H
  exact (not_le_of_gt ((div_lt_iff₀ hd).mp ht)) (by
    unfold C; rw [mul_comm (N:ℝ)]; exact H)

end PlanarHarmonic
