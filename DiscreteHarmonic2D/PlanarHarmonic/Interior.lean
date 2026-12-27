import PlanarHarmonic.Thin

/-! # Interior layers by stopping the difference recursion -/
noncomputable section
namespace PlanarHarmonic
open Real

def topCost (r k : ℕ) (L : ℝ) := (6^k*L) * exp (r+k:ℝ)

theorem layer_bound {u : Field} (hu : Harmonic u) {r k : ℕ}
    {L : ℝ} (hl : 0 ≤ L) (hin : ∀ x, rad x ≤ r → |u x| ≤ L)
    (top : ∀ i, 2*k ≤ i → i+2*k ≤ r+k → |row u (r+k) i| ≤ topCost r k L)
    {t i : ℕ} (ht : r ≤ t) (ht' : t ≤ r+k) (hi : 3*k ≤ i) (hi' : i+3*k ≤ t) :
    |row u t i| ≤ topCost r k L := by
  let A := topCost r k L
  have ha : 6^k * L ≤ A := le_mul_of_one_le_right (by positivity)
    (one_le_exp (by positivity))
  have ha₀ : L ≤ A := (le_mul_of_one_le_left hl (one_le_pow₀ (by norm_num))).trans ha
  have hA : 0 ≤ A := hl.trans ha₀
  have aux : ∀ n m t i : ℕ, n+m=k → r ≤ t → t ≤ r+k → 3*k ≤ i+m → i+3*k ≤ t →
      |diff m (row u t) i| ≤ 2^m*A := by
    intro n
    induction n with
    | zero =>
      intro m t i hm ht ht' hi hi'
      have : m=k := by omega
      subst m
      exact (propagated_diff hu hin k ht' (by omega : k ≤ i) (by omega)).trans
        (ha.trans (le_mul_of_one_le_left hA (one_le_pow₀ (by norm_num))))
    | succ n ih =>
      intro m t i hm ht ht' hi hi'
      by_cases h₁ : t=r
      · apply diff_bound
        intro j hj hj'
        rw [abs_row]
        refine (hin _ ?_).trans ha₀
        simp only [rad]
        omega
      by_cases h₂ : t=r+k
      · subst t
        exact diff_bound (fun j hj hj' => top j (by omega) (by omega))
      have h₃ := abs_le.mp (ih (m+1) (t+1) i (by omega) (by omega) (by omega) (by omega) (by omega))
      have h₄ := abs_le.mp (ih (m+1) (t-1) (i-1)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [pow_succ] at h₃ h₄
      have h₅ := row_step hu (by omega : 2 ≤ t+1) (by omega : 1 ≤ i) m
      rw [show t+1-2=t-1 by omega, Nat.add_sub_cancel] at h₅
      have h₆ : diff (m+1) (row u (t-1)) (i-1) =
          diff m (row u (t-1)) i - diff m (row u (t-1)) (i-1) := by
        unfold diff
        rw [Function.iterate_succ_apply']
        unfold fwdDiff
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
      apply abs_le.mpr
      constructor <;> linarith only [h₃,h₄,h₅,h₆]
  simpa only [diff,Function.iterate_zero,id_eq,pow_zero,one_mul]
    using aux k 0 t i (by omega) ht ht' (by omega) hi'

end PlanarHarmonic
