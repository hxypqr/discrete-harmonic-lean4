import Sparse3D.SparseMoments

/-! The operator t ∂/∂t evaluated at −1 gives the signed moments.
Multiplication by 1+t moves the k-th moment into the span of lower ones. -/

namespace Sparse3D.Blowup
open Finset LaurentPolynomial
noncomputable section

abbrev LP := LaurentPolynomial ℂ

def moment (f : LP) (k : ℕ) : ℂ :=
  f.coeff.sum (fun j c => c * (-1 : ℂ)^j * (j:ℂ)^k)

lemma moment_add (f g : LP) (k : ℕ) :
    moment (f+g) k = moment f k + moment g k := by
  unfold moment
  simp only [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index' <;> intros <;> ring

lemma moment_term (a : ℂ) (m : ℤ) (k : ℕ) :
    moment (C a * T m) k = a * (-1 : ℂ)^m * (m:ℂ)^k := by
  rw [← single_eq_C_mul_T]
  simp only [moment,AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

lemma moment_shift (f : LP) (k : ℕ) :
    moment (f * (1+T 1)) k =
      -(∑ i ∈ range k, moment f i * (k.choose i:ℂ)) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_mul,moment_add,hp,hq,sum_add_distrib,neg_add]
  | C_mul_T m a =>
    rw [mul_add,mul_one,mul_T_assoc,moment_add]
    simp only [moment_term,Int.cast_add,Int.cast_one]
    rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),zpow_one,add_pow,sum_range_succ]
    simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one]
    rw [mul_add]
    conv_rhs =>
      arg 1
      enter [2,i]
      rw [mul_assoc]
    rw [← mul_sum]
    ring

lemma moment_dvd (n : ℕ) (f : LP) (hd : (1 + T 1)^n ∣ f) :
    ∀ k : ℕ, k < n → moment f k = 0 := by
  induction n generalizing f with
  | zero => intro k hk; omega
  | succ n ih =>
    obtain ⟨g,rfl⟩ := hd
    intro k hk
    rw [pow_succ,mul_right_comm,moment_shift]
    have h := ih ((1+T 1)^n * g) (dvd_mul_right _ _)
    rw [sum_eq_zero,neg_zero]
    intro i hi
    rw [h i (by have := mem_range.mp hi; omega),zero_mul]

/-- A nonzero Laurent polynomial divisible by (1+t)^n has at least n+1 terms. -/
theorem sparse_laurent (n : ℕ) (f : LP) (hf : f ≠ 0) (hd : (1 + T 1)^n ∣ f) :
    n < f.coeff.support.card := by
  obtain ⟨m,hm⟩ : ∃ m, f.coeff m ≠ 0 := by
    by_contra! h
    apply hf
    ext m
    simp [h]
  refine moment_bound n f.coeff.support (fun j => f.coeff j * (-1:ℂ)^j) m
    (Finsupp.mem_support_iff.mpr hm) (mul_ne_zero hm (zpow_ne_zero _ (by norm_num))) ?_
  exact moment_dvd n f hd

end
end Sparse3D.Blowup
