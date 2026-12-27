import PlanarHarmonic.Rolle

/-! # Tilted rows and the finite diamond recursion -/
noncomputable section
namespace PlanarHarmonic
open Real

def row (u : Field) (t i : ℕ) : ℝ := (-1:ℝ)^i * u (i,(t:ℤ)-i)

@[simp] theorem abs_row (u : Field) (t i : ℕ) :
    |row u t i| = |u (i,(t:ℤ)-i)| := by simp [row,abs_mul]

theorem row_step {u : Field} (hu : Harmonic u) {t i : ℕ}
    (ht : 2 ≤ t) (hi : 1 ≤ i) (m : ℕ) :
    diff (m+1) (row u t) i = -4 * diff m (row u (t-1)) i +
      diff m (row u (t-2)) i - diff m (row u (t-2)) (i-1) := by
  induction m generalizing i with
  | zero =>
    simp only [diff, Nat.zero_add,Function.iterate_one,Function.iterate_zero,id_eq,fwdDiff,row]
    have h := hu ((i:ℤ),(t:ℤ)-1-i)
    simp only [e₁,e₂,Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero] at h
    rw [Nat.cast_add_one,Nat.cast_sub hi,Nat.cast_sub (by omega : 1 ≤ t),
      Nat.cast_sub ht,Nat.cast_one,Nat.cast_ofNat,pow_succ,
      show (t:ℤ)-2-(i-1) = t-1-i by ring,show (t:ℤ)-(i+1) = t-1-i by ring]
    rw [show (t:ℤ)-1-i+1=t-i by ring, show (t:ℤ)-1-i-1=t-2-i by ring] at h
    have hh : (-1:ℝ)^i = -(-1:ℝ)^(i-1) := by
      calc
        _ = (-1:ℝ)^(i-1+1) := by rw [Nat.sub_add_cancel hi]
        _ = _ := by rw [pow_succ]; ring
    rw [hh]
    linear_combination (-1:ℝ)^(i-1) * h
  | succ m ih =>
    have ds (l n j : ℕ) : diff (l+1) (row u n) j =
        diff l (row u n) (j+1) - diff l (row u n) j := by
      unfold diff; rw [Function.iterate_succ_apply']; rfl
    rw [ds (m+1), ih (by omega : 1 ≤ i+1), ih hi, ds m (t-1),ds m (t-2),ds m (t-2),
      Nat.sub_add_cancel hi,Nat.add_sub_cancel]
    ring

theorem diff_bound {f : ℕ → ℝ} {M : ℝ} {i k : ℕ}
    (h : ∀ j, i ≤ j → j ≤ i+k → |f j| ≤ M) : |diff k f i| ≤ 2^k*M := by
  induction k generalizing i with
  | zero => simpa [diff] using h i le_rfl le_rfl
  | succ k ih =>
    have h₁ := ih (i:=i+1) (fun j ha hb => h j (by omega) (by omega))
    have h₂ := ih (i:=i) (fun j ha hb => h j ha (by omega))
    rw [show diff (k+1) f i = diff k f (i+1) - diff k f i by
      unfold diff;rw [Function.iterate_succ_apply'];rfl, pow_succ]
    linarith [abs_sub (diff k f (i+1)) (diff k f i)]

theorem propagated_diff {u : Field} (hu : Harmonic u) {r : ℕ} {L : ℝ}
    (hl : ∀ x, rad x ≤ r → |u x| ≤ L) {t i : ℕ} (k : ℕ)
    (ht : t ≤ r+k) (hi : k ≤ i) (hj : i+2*k ≤ t) :
    |diff k (row u t) i| ≤ 6^k*L := by
  induction k generalizing t i with
  | zero =>
    simp only [diff,Function.iterate_zero,id_eq,abs_row,pow_zero,one_mul]
    apply hl
    simp only [rad]
    omega
  | succ k ih =>
    rw [row_step hu (by omega : 2 ≤ t) (by omega : 1 ≤ i) k,pow_succ]
    have h₁ := abs_le.mp (ih (t:=t-1) (i:=i) (by omega) (by omega) (by omega))
    have h₂ := abs_le.mp (ih (t:=t-2) (i:=i) (by omega) (by omega) (by omega))
    have h₃ := abs_le.mp (ih (t:=t-2) (i:=i-1) (by omega) (by omega) (by omega))
    apply abs_le.mpr
    constructor <;> linarith

end PlanarHarmonic
