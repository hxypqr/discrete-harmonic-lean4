import PlanarHarmonic.Patch

/-! Translations and centered differences preserve the tilted equation.
Each translation of a squared sum costs only its lattice radius. -/
noncomputable section
namespace PlanarHarmonic.Packet
open Real Critical Finset
variable {u b : ℝ} {g : Field} {r s : ℕ}

theorem translate_eq (he : Equation u b g) (h : Point) :
    Equation u b (fun z => g (z+h)) := by
  intro i j
  rcases h with ⟨a,d⟩
  simp only [Prod.mk_add_mk]
  rw [add_right_comm i 1,sub_add_eq_add_sub i 1,
    add_right_comm j 1,sub_add_eq_add_sub j 1]
  exact he (i+a) (j+d)

theorem err_eq (he : Equation u b g) (h : Point) (X : ℝ) :
    Equation u b (err h X g) := by
  intro i j
  have hp := translate_eq he h i j
  have hm := translate_eq he (-h) i j
  have h₀ := he i j
  simp only [err,sub_eq_add_neg] at hp hm h₀ ⊢
  linear_combination hp / 2 + hm / 2 - X * h₀

theorem translated_err_eq (he : Equation u b g) (h k : Point) (X : ℝ) :
    Equation u b (fun z => err k X g (z+h)) :=
  translate_eq (err_eq he k X) h

theorem drift_err_eq (he : Equation u b g) (h : Point) (X : ℝ) :
    Equation u b (err h X (drift g)) :=
  err_eq (drift_eq he) h X

theorem sqMass_shift (g : Field) (h : Point) (hr : r + rad h ≤ s) :
    sqMass (fun z => g (z+h)) r ≤ sqMass g s := by
  have hs : (diamond r).image (fun z => z+h) ⊆ diamond s := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [mem_diamond] at hz ⊢
    exact (rad_add _ _).trans ((Nat.add_le_add_right hz _).trans hr)
  have h₁ := sum_le_sum_of_subset_of_nonneg (f:=fun z => g z^2) hs
    (fun _ _ _ => sq_nonneg _)
  rw [sum_image (show Set.InjOn (fun z => z+h) (diamond r) from
    fun _ _ _ _ he => add_right_cancel he)] at h₁
  exact h₁

theorem sqMass_sub (g : Field) (h : Point) (hr : r + rad h ≤ s) :
    sqMass (fun z => g (z-h)) r ≤ sqMass g s := by
  have hneg : rad (-h) = rad h := by simp [rad]
  simpa only [sub_eq_add_neg] using sqMass_shift g (-h) (r:=r) (s:=s) (by rwa [hneg])

theorem sqMass_mono (g : Field) (hr : r ≤ s) :
    sqMass g r ≤ sqMass g s := by
  simpa only [add_zero] using sqMass_shift g 0 (r:=r) (s:=s) (by simpa using hr)

private lemma sq_step {a U A B : ℝ} (h : A ≤ a^2 * B) (hb : B ≤ U^2) :
    A ≤ (a*U)^2 := by
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg a))

/-- One collar for each centered error and one extra collar for the drift.
The shifted pair is taken from a common diamond of radius 3r + 1. -/
theorem iterate {K u b θ ψ U : ℝ} {r : ℕ} {g : Field}
    (hc : Collar K u b θ ψ r) (hr : 1000 ≤ r)
    (he : Equation u b g) (hm : sqMass g (3*r+r/2) ≤ U^2) :
    Iterated K θ ψ r g U := by
  have ht (s : ℕ) (hs : s ≤ 3*r+r/2) : sqMass g s ≤ U^2 :=
    (sqMass_mono g hs).trans hm
  have hgrad := sq_step (hc.gradient g he (3*r+r/20)) (ht _ (by omega))
  have hx := sq_step (hc.first g he (3*r+1)) (ht _ (by omega))
  have h₁ : 3*r + rad e₁ ≤ 3*r + 1 := le_rfl
  exact {
    base := ht _ (by omega)
    grad := (sqMass_mono _ (by omega)).trans hgrad
    x := (sqMass_mono _ (by omega)).trans hx
    y := sq_step (hc.second g he _) (ht _ (by omega))
    plus := (sqMass_shift _ e₁ h₁).trans hx
    minus := (sqMass_sub _ e₁ h₁).trans hx
    dx := sq_step (hc.first _ (drift_eq he) _) hgrad
    dy := sq_step (hc.second _ (drift_eq he) _) hgrad
  }

end PlanarHarmonic.Packet
