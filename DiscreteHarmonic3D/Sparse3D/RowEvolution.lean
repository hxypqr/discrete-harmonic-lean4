import Sparse3D.LaurentOrder

/-! Propagation of the Laurent divisibility along the forward front.
The time indices zero and one represent the two initial layers. -/

namespace Sparse3D.Blowup
open LaurentPolynomial
noncomputable section

variable {h : ℤ} {b : LP} {F : ℕ → ℤ → LP}

/-- Horizontal rows of the two-layer recurrence, with any backward coefficient. -/
structure RowEvolution (h : ℤ) (b : LP) (F : ℕ → ℤ → LP) : Prop where
  start : ∀ n : ℕ, n ≤ 1 → ∀ s : ℤ, h < s → F n s = 0
  step : ∀ n s, F (n+2) s = 6 * F (n+1) s - (1 + T 1) * F (n+1) (s-1) -
    b * F (n+1) (s+1) - F n s

theorem RowEvolution.divisible (hf : RowEvolution h b F) (n : ℕ) (s : ℤ)
    (k : ℕ) (hk : h + k ≤ s) : (1 + T 1)^k ∣ F n s := by
  induction n using Nat.twoStepInduction generalizing s k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => rw [hf.start 0 (by omega) s (by omega)]; exact dvd_zero _
  | one =>
    cases k with
    | zero => simp
    | succ k => rw [hf.start 1 (by omega) s (by omega)]; exact dvd_zero _
  | more n ih ih' =>
    rw [hf.step]
    refine dvd_sub (dvd_sub (dvd_sub (dvd_mul_of_dvd_right (ih' s k hk) _) ?_)
      (dvd_mul_of_dvd_right (ih' (s+1) k (by omega)) _)) (ih s k hk)
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih' (s-1) k (by omega))

theorem RowEvolution.row_count (hf : RowEvolution h b F) (n j : ℕ)
    (hne : F (n+1) (h+n-j) ≠ 0) :
    n-j < (F (n+1) (h+n-j)).coeff.support.card := by
  by_cases hj : j ≤ n
  · exact sparse_laurent _ _ hne (hf.divisible _ _ _ (by omega))
  · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ j)]
    exact sparse_laurent _ _ hne (by simp)

end
end Sparse3D.Blowup
