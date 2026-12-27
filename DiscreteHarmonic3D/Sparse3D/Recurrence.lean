import Mathlib

/-!
# Bilateral characteristic recurrences

The exact, one-dimensional recurrence used in the characteristic-plane
classification in the manuscript, lines 549–561.  All indices are integers;
in particular the uniqueness statement controls both directions from 0 and 1.
-/

namespace Sparse3D

/-- The vertical recurrence for a harmonic function on one characteristic plane. -/
def VerticalRecurrence (g : ℤ → ℂ) : Prop :=
  ∀ z, g (z + 1) + g (z - 1) = 6 * g z

/-- Two consecutive values determine a bilateral recurrence solution. -/
theorem verticalRecurrence_unique {f g : ℤ → ℂ}
    (hf : VerticalRecurrence f) (hg : VerticalRecurrence g)
    (hzero : f 0 = g 0) (hone : f 1 = g 1) : f = g := by
  have hp : ∀ z : ℤ, f z = g z ∧ f (z + 1) = g (z + 1) := by
    intro z
    induction z with
    | zero => simpa using And.intro hzero hone
    | succ z ih =>
        refine ⟨ih.2, ?_⟩
        have hf' := hf (z + 1)
        have hg' := hg (z + 1)
        simp only [add_sub_cancel_right] at hf' hg'
        rw [ih.1, ih.2] at hf'
        linear_combination hf' - hg'
    | pred z ih =>
        refine ⟨?_, by simpa using ih.1⟩
        have hf' := hf (- (z : ℤ))
        have hg' := hg (- (z : ℤ))
        rw [ih.1, ih.2] at hf'
        linear_combination hf' - hg'
  funext z
  exact (hp z).1

/-- The root equation gives a solution at every integer, including negative indices. -/
theorem verticalRecurrence_zpow {lam : ℂ} (hne : lam ≠ 0)
    (hroot : lam + lam⁻¹ = 6) : VerticalRecurrence (fun z => lam ^ z) := by
  intro z
  dsimp
  rw [zpow_add_one₀ hne, zpow_sub_one₀ hne, ← mul_add, hroot]
  ring

/-- Linear combinations of bilateral recurrence solutions are solutions. -/
theorem VerticalRecurrence.linearCombination {f g : ℤ → ℂ}
    (hf : VerticalRecurrence f) (hg : VerticalRecurrence g) (A B : ℂ) :
    VerticalRecurrence (fun z => A * f z + B * g z) := by
  intro z
  have hf' := hf z
  have hg' := hg z
  dsimp
  linear_combination A * hf' + B * hg'

/-- The characteristic expression satisfies the vertical recurrence. -/
theorem verticalRecurrence_modes {lam : ℂ} (hne : lam ≠ 0)
    (hroot : lam + lam⁻¹ = 6) (A B : ℂ) :
    VerticalRecurrence (fun z => A * lam ^ z + B * (lam⁻¹) ^ z) := by
  apply VerticalRecurrence.linearCombination (verticalRecurrence_zpow hne hroot)
  apply verticalRecurrence_zpow (inv_ne_zero hne)
  simpa [add_comm] using hroot

/-- Explicit root coefficients recover every bilateral recurrence solution. -/
theorem verticalRecurrence_explicit {g : ℤ → ℂ} (hg : VerticalRecurrence g)
    {lam : ℂ} (hne : lam ≠ 0) (hroot : lam + lam⁻¹ = 6) (hdist : lam ≠ lam⁻¹) :
    ∀ z : ℤ,
      g z = ((g 1 - g 0 * lam⁻¹) / (lam - lam⁻¹)) * lam ^ z +
        ((g 0 * lam - g 1) / (lam - lam⁻¹)) * (lam⁻¹) ^ z := by
  have hden : lam - lam⁻¹ ≠ 0 := sub_ne_zero.mpr hdist
  have heq := verticalRecurrence_unique hg
    (verticalRecurrence_modes hne hroot
      ((g 1 - g 0 * lam⁻¹) / (lam - lam⁻¹))
      ((g 0 * lam - g 1) / (lam - lam⁻¹)))
  have hzero : g 0 =
      ((g 1 - g 0 * lam⁻¹) / (lam - lam⁻¹)) * lam ^ (0 : ℤ) +
      ((g 0 * lam - g 1) / (lam - lam⁻¹)) * (lam⁻¹) ^ (0 : ℤ) := by
    simp only [zpow_zero, mul_one]
    rw [← add_div]
    apply (eq_div_iff hden).2
    ring
  have hone : g 1 =
      ((g 1 - g 0 * lam⁻¹) / (lam - lam⁻¹)) * lam ^ (1 : ℤ) +
      ((g 0 * lam - g 1) / (lam - lam⁻¹)) * (lam⁻¹) ^ (1 : ℤ) := by
    simp only [zpow_one]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (eq_div_iff hden).2
    ring
  intro z
  exact congrFun (heq hzero hone) z

/-- Existential form of the exact characteristic-root classification. -/
theorem verticalRecurrence_iff_modes {g : ℤ → ℂ} {lam : ℂ}
    (hne : lam ≠ 0) (hroot : lam + lam⁻¹ = 6) (hdist : lam ≠ lam⁻¹) :
    VerticalRecurrence g ↔ ∃ A B : ℂ, ∀ z : ℤ,
      g z = A * lam ^ z + B * (lam⁻¹) ^ z := by
  constructor
  · intro hg
    exact ⟨_, _, verticalRecurrence_explicit hg hne hroot hdist⟩
  · rintro ⟨A, B, h⟩
    have heq : g = fun z => A * lam ^ z + B * (lam⁻¹) ^ z := funext h
    rw [heq]
    exact verticalRecurrence_modes hne hroot A B

/-- Distinct characteristic roots make the two mode coefficients unique. -/
theorem modeCoefficients_unique {lam A B C D : ℂ}
    (hdist : lam ≠ lam⁻¹)
    (h : ∀ z : ℤ, A * lam ^ z + B * (lam⁻¹) ^ z =
      C * lam ^ z + D * (lam⁻¹) ^ z) : A = C ∧ B = D := by
  have hzero := h 0
  have hone := h 1
  simp only [zpow_zero, mul_one] at hzero
  simp only [zpow_one] at hone
  have hmul : (A - C) * (lam - lam⁻¹) = 0 := by
    linear_combination hone - lam⁻¹ * hzero
  have hA : A = C := sub_eq_zero.mp
    ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hdist))
  exact ⟨hA, by linear_combination hzero - hA⟩

/-- The larger positive root appearing in the manuscript. -/
noncomputable def characteristicRoot : ℂ := ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ)

theorem characteristicRoot_ne_zero : characteristicRoot ≠ 0 := by
  change ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ) ≠ 0
  exact_mod_cast (show (3 + 2 * Real.sqrt 2 : ℝ) ≠ 0 by positivity)

theorem characteristicRoot_inverse :
    characteristicRoot⁻¹ = ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ) := by
  apply inv_eq_of_mul_eq_one_right
  change ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ) *
    ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ) = 1
  norm_cast
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem characteristicRoot_equation :
    characteristicRoot + characteristicRoot⁻¹ = 6 := by
  rw [characteristicRoot_inverse]
  change ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ) +
    ((3 - 2 * Real.sqrt 2 : ℝ) : ℂ) = 6
  norm_cast
  ring

theorem characteristicRoot_distinct : characteristicRoot ≠ characteristicRoot⁻¹ := by
  rw [characteristicRoot_inverse]
  intro h
  have hh : (3 + 2 * Real.sqrt 2 : ℝ) = 3 - 2 * Real.sqrt 2 :=
    Complex.ofReal_injective h
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  linarith

/-- The paper's exact vertical mode formula, with the specified root 3 + 2√2. -/
theorem verticalRecurrence_iff_characteristicModes {g : ℤ → ℂ} :
    VerticalRecurrence g ↔ ∃ A B : ℂ, ∀ z : ℤ,
      g z = A * characteristicRoot ^ z + B * characteristicRoot ^ (-z) := by
  simpa only [inv_zpow, zpow_neg] using
    (verticalRecurrence_iff_modes (g := g) characteristicRoot_ne_zero
      characteristicRoot_equation characteristicRoot_distinct)

/-- A nonzero recurrence solution has mode coefficients that are not both zero. -/
theorem verticalRecurrence_nonzero_characteristicModes {g : ℤ → ℂ}
    (hg : VerticalRecurrence g) (hnot : g ≠ 0) :
    ∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ z : ℤ,
      g z = A * characteristicRoot ^ z + B * characteristicRoot ^ (-z) := by
  obtain ⟨A, B, h⟩ := verticalRecurrence_iff_characteristicModes.mp hg
  refine ⟨A, B, ?_, h⟩
  by_contra! hz
  apply hnot
  funext z
  simpa [hz.1, hz.2] using h z

/-- Distinct integer powers of the concrete positive characteristic root are distinct. -/
theorem characteristicRoot_zpow_injective :
    Function.Injective (fun z : ℤ => characteristicRoot ^ z) := by
  intro m n h
  have hpos : (0 : ℝ) < 3 + 2 * Real.sqrt 2 := by positivity
  have hne : (3 + 2 * Real.sqrt 2 : ℝ) ≠ 1 := by
    have hs := Real.sqrt_nonneg (2 : ℝ)
    linarith
  apply zpow_right_injective₀ hpos hne
  change ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ) ^ m =
    ((3 + 2 * Real.sqrt 2 : ℝ) : ℂ) ^ n at h
  exact_mod_cast h

/-- Two distinct integer zeros force both characteristic-mode coefficients to vanish. -/
theorem characteristicModes_two_zeros {A B : ℂ} {m n : ℤ} (hmn : m ≠ n)
    (hm : A * characteristicRoot ^ m + B * characteristicRoot ^ (-m) = 0)
    (hn : A * characteristicRoot ^ n + B * characteristicRoot ^ (-n) = 0) :
    A = 0 ∧ B = 0 := by
  have normalized (z : ℤ)
      (hz : A * characteristicRoot ^ z + B * characteristicRoot ^ (-z) = 0) :
      A * characteristicRoot ^ (2 * z) + B = 0 := by
    have hmul := congrArg (fun w : ℂ => w * characteristicRoot ^ z) hz
    simpa only [add_mul, mul_assoc, ← zpow_add₀ characteristicRoot_ne_zero,
      neg_add_cancel, zpow_zero, mul_one, zero_mul, two_mul] using hmul
  have hm' := normalized m hm
  have hn' := normalized n hn
  have hp : A * (characteristicRoot ^ (2 * m) - characteristicRoot ^ (2 * n)) = 0 := by
    linear_combination hm' - hn'
  have hdiff : characteristicRoot ^ (2 * m) - characteristicRoot ^ (2 * n) ≠ 0 := by
    intro h
    have heq := characteristicRoot_zpow_injective (sub_eq_zero.mp h)
    apply hmn
    omega
  have hA : A = 0 := (mul_eq_zero.mp hp).resolve_right hdiff
  exact ⟨hA, by simpa [hA] using hm'⟩

/-- A nontrivial exact mode has at most one integer zero. -/
theorem characteristicModes_zeroSet_subsingleton {A B : ℂ}
    (hAB : A ≠ 0 ∨ B ≠ 0) :
    {z : ℤ | A * characteristicRoot ^ z + B * characteristicRoot ^ (-z) = 0}.Subsingleton := by
  intro m hm n hn
  by_contra hmn
  have hz := characteristicModes_two_zeros hmn hm hn
  exact hAB.elim (fun hA => hA hz.1) (fun hB => hB hz.2)

/-- The one-dimensional ingredient of `cor:one-plane-density`:
at most one missing vertical level. -/
theorem verticalRecurrence_zeroSet_subsingleton {g : ℤ → ℂ}
    (hg : VerticalRecurrence g) (hnot : g ≠ 0) :
    {z : ℤ | g z = 0}.Subsingleton := by
  obtain ⟨A, B, hAB, h⟩ := verticalRecurrence_nonzero_characteristicModes hg hnot
  intro m hm n hn
  apply characteristicModes_zeroSet_subsingleton hAB
  · simpa only [Set.mem_setOf_eq, ← h m] using hm
  · simpa only [Set.mem_setOf_eq, ← h n] using hn

end Sparse3D
