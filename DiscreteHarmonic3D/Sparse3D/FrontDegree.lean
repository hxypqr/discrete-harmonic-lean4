import Mathlib

/-! After division by (-a)^n the first subdiagonal is A = -6/a.
The lower two diagonals disappear under finite differences. -/
noncomputable section
namespace Sparse3D.Front
open Polynomial Finset
open scoped Classical
variable {F : Type*} [Field F] {A B C₀ c : F} {f : ℕ → ℕ → F}

def diff (k : ℕ) (g : ℕ → F) : ℕ → F := (fwdDiff 1)^[k] g

theorem next (k : ℕ) (g : ℕ → F) (n : ℕ) :
    diff (k+1) g n = diff k g (n+1) - diff k g n := by
  rw [diff,Function.iterate_succ_apply']; rfl

structure Rec (A B C₀ c : F) (f : ℕ → ℕ → F) : Prop where
  top : ∀ n, f 0 n = c
  one : ∀ n, 1 ≤ n → f 1 (n+1) - f 1 n = A * f 0 n
  step : ∀ j n, j+2 ≤ n → f (j+2) (n+1) - f (j+2) n =
    A * f (j+1) n + B * f j n + C₀ * f j (n-1)

theorem commute (h : Rec A B C₀ c f) (j k n : ℕ) (hn : j+2 ≤ n) :
    diff (k+1) (f (j+2)) n =
      A * diff k (f (j+1)) n + B * diff k (f j) n + C₀ * diff k (f j) (n-1) := by
  induction k generalizing n with
  | zero => exact h.step j n hn
  | succ k ih =>
    rw [next (k+1),ih (n+1) (by omega),ih n hn,next k,next k,next k,
      show n-1+1 = n by omega,show n+1-1 = n by omega]
    ring

theorem leading (h : Rec A B C₀ c f) (j n : ℕ) (hn : j ≤ n) :
    diff j (f j) n = A^j*c := by
  induction j using Nat.twoStepInduction generalizing n with
  | zero => simpa [diff] using h.top n
  | one => simpa [h.top] using (show diff 1 (f 1) n = A * f 0 n from h.one n hn)
  | more j ih ih' =>
    rw [commute h j (j+1) n hn,ih' n (by omega),next j,next j,
      ih (n+1) (by omega),ih n (by omega),ih (n-1) (by omega),ih (n-1+1) (by omega)]
    ring

theorem vanish (h : Rec A B C₀ c f) {j k n : ℕ} (hk : j < k) (hn : j ≤ n) :
    diff k (f j) n = 0 := by
  induction k, hk using Nat.le_induction generalizing n with
  | base => rw [next,leading h _ _ (by omega),leading h _ _ hn,sub_self]
  | succ k _ ih => rw [next,ih (n := n+1) (by omega),ih hn,sub_self]

variable [CharZero F]

def poly (f : ℕ → ℕ → F) (j : ℕ) : F[X] :=
  ∑ k ∈ range (j+1), C (diff k (f j) j) * preHilbertPoly F k k

theorem represent (h : Rec A B C₀ c f) {j m : ℕ} (hm : j ≤ m) :
    (poly f j).eval (m:F) = f j (j+m) := by
  have he := shift_eq_sum_fwdDiff_iter 1 (f j) m j
  simp only [smul_eq_mul, mul_one, nsmul_eq_mul] at he
  rw [he,poly,eval_finsetSum]
  refine (sum_congr rfl ?_).trans (sum_subset (range_mono (Nat.succ_le_succ hm)) ?_)
  · intro k hk
    have hkm : k ≤ m := by simp at hk; omega
    rw [eval_mul,eval_C,preHilbertPoly_eq_choose_sub_add F k hkm,Nat.sub_add_cancel hkm,mul_comm]
    rfl
  · intro k _ hk
    simp only [mem_range] at hk
    change _ * diff k (f j) j = 0
    rw [vanish h (by omega) le_rfl,mul_zero]

theorem degree (h : Rec A B C₀ c f) (ha : A ≠ 0) (hc : c ≠ 0) (j : ℕ) :
    (poly f j).natDegree = j ∧ poly f j ≠ 0 := by
  have hu : (poly f j).natDegree ≤ j := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add,natDegree_preHilbertPoly]
    exact Nat.le_of_lt_succ (mem_range.mp hk)
  have hv : (poly f j).coeff j ≠ 0 := by
    rw [poly,finsetSum_coeff,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · rw [coeff_C_mul,coeff_preHilbertPoly_self,leading h j j le_rfl]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) hc)
        (inv_ne_zero (by exact_mod_cast (Nat.factorial_pos j).ne'))
    · intro k hk hne
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt,mul_zero]
      rw [natDegree_preHilbertPoly]
      have := mem_range.mp hk
      omega
  exact ⟨le_antisymm hu (le_natDegree_of_ne_zero hv),fun he => hv (by rw [he,coeff_zero])⟩

end Sparse3D.Front
