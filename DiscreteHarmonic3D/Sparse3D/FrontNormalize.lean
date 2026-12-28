import Sparse3D.FrontCount

/-! Normalize the actual two-layer recurrence by a geometric factor. -/
noncomputable section
namespace Sparse3D.Front
open Sparse3D.Blowup LaurentPolynomial
open scoped Classical
variable {F : Type*} [_root_.Field F] {q : ℤ} {b : LP} {U : ℕ → ℤ → LP}

theorem beyond (h : RowEvolution q b U) (n : ℕ) (s : ℤ)
    (hs : q + (↑(n-1:ℕ):ℤ) < s) : U n s = 0 := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => exact h.start 0 (by omega) _ (by omega)
  | one => exact h.start 1 (by omega) _ (by omega)
  | more n ih ih' =>
    rw [h.step,ih' s (by omega),ih' (s-1) (by omega),ih' (s+1) (by omega),ih s (by omega)]
    ring

def normRow (U : ℕ → ℤ → LP) (q : ℤ) (φ : LP →+* F) (v : F) (j n : ℕ) : F :=
  φ (U (n+1) (q+n-j)) * v^n

theorem normalized (h : RowEvolution q b U) (φ : LP →+* F) {v : F}
    (hv : φ (1 + T 1) * v = -1) :
    Rec (6*v) (-φ b*v) (-v^2) (φ (U 1 q)) (normRow U q φ v) := by
  have aux (n : ℕ) (s : ℤ) :
      φ (U (n+2) s)*v^(n+1) - φ (U (n+1) (s-1))*v^n =
        6*v*(φ (U (n+1) s)*v^n) - φ b*v*(φ (U (n+1) (s+1))*v^n) -
        φ (U n s)*v^(n+1) := by
    rw [h.step,map_sub,map_sub,map_sub,map_mul,map_mul,map_mul,map_ofNat,pow_succ]
    linear_combination -φ (U (n+1) (s-1)) * v^n * hv
  constructor
  · intro n
    induction n with
    | zero => simp [normRow]
    | succ n ih =>
      rw [← ih]
      unfold normRow
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero]
      have he := aux n (q+(n+1))
      rw [beyond h (n+1) (q+(n+1)) (by omega),beyond h (n+1) (q+(n+1)+1) (by omega),
        beyond h n (q+(n+1)) (by omega),show q+(n+1)-1 = q+n by omega] at he
      exact sub_eq_zero.mp (by simpa using he)
  · intro n hn
    have he := aux n (q+n)
    rw [beyond h (n+1) (q+n+1) (by omega),beyond h n (q+n) (by omega)] at he
    simpa [normRow,← add_assoc] using he
  · intro j n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have he := aux (m+1) (q+(m+1)-(j+1))
    unfold normRow
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    rw [show q+((m:ℤ)+1+1)-(j+2) = q+(m+1)-(j+1) by omega,
        show q+((m:ℤ)+1)-(j+2) = q+(m+1)-(j+1)-1 by omega,
        show q+((m:ℤ)+1)-(j:ℤ) = q+(m+1)-(j+1)+1 by omega,
        show q+(m:ℤ)-(j:ℤ) = q+(m+1)-(j+1) by omega,he]
    ring

theorem row_active (φ : LP →+* F) {v : F} {j n N : ℕ}
    (hn : n ∈ active (normRow U q φ v) N j) : U (n+1) (q+n-j) ≠ 0 := by
  intro hz
  apply (Finset.mem_filter.mp hn).2
  simp [normRow,hz]

end Sparse3D.Front
