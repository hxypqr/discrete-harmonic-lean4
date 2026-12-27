import PlanarHarmonic.Basic

/-! # A discrete Bernstein estimate by iterated four-point averages
The weight is a positive eigenfunction of the lattice adjacency operator.
The proof does not assume any integral gradient estimate.
-/
noncomputable section
namespace PlanarHarmonic
open Real

def pair (p : ℝ) (x : ℤ) : ℝ := exp (p*x) + exp (-(p*x))
def weight (p : ℝ) (x : Point) : ℝ := pair p x.1 * pair p x.2

theorem pair_pos (p : ℝ) (x : ℤ) : 0 < pair p x := by
  unfold pair
  positivity

theorem weight_pos (p : ℝ) (x : Point) : 0 < weight p x :=
  mul_pos (pair_pos _ _) (pair_pos _ _)

theorem pair_est {p : ℝ} (hp : 0 ≤ p) (x : ℤ) :
    exp (p * x.natAbs) ≤ pair p x ∧ pair p x ≤ 2 * exp (p * x.natAbs) := by
  have hl : -(x.natAbs:ℝ) ≤ (x:ℝ) := by rw [← Int.cast_natCast]; exact_mod_cast (by omega : -(x.natAbs:ℤ) ≤ x)
  have hr : (x:ℝ) ≤ (x.natAbs:ℝ) := by rw [← Int.cast_natCast]; exact_mod_cast (by omega : x ≤ (x.natAbs:ℤ))
  unfold pair
  constructor
  · rcases le_total 0 x with h|h
    · have eq : (x.natAbs:ℝ) = x := by rw [← Int.cast_natCast]; exact_mod_cast (by omega : (x.natAbs:ℤ) = x)
      rw [eq]
      exact le_add_of_nonneg_right (exp_pos _).le
    · have eq : (x.natAbs:ℝ) = -x := by rw [← Int.cast_natCast]; exact_mod_cast (by omega : (x.natAbs:ℤ) = -x)
      rw [eq,mul_neg]
      exact le_add_of_nonneg_left (exp_pos _).le
  · rw [two_mul]
    exact add_le_add (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hp))
      (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hl hp]))

theorem weight_est {p : ℝ} (hp : 0 ≤ p) (x : Point) :
    exp (p * rad x) ≤ weight p x ∧ weight p x ≤ 4 * exp (p * rad x) := by
  rw [rad, Nat.cast_add, mul_add, exp_add, weight]
  obtain ⟨ha,hb⟩ := pair_est hp x.1
  obtain ⟨hc,hd⟩ := pair_est hp x.2
  exact ⟨mul_le_mul ha hc (exp_pos _).le (pair_pos _ _).le, by
    nlinarith only [mul_le_mul hb hd (pair_pos _ _).le (by positivity)]⟩

theorem pair_step (p : ℝ) (x : ℤ) :
    pair p (x+1) + pair p (x-1) = (exp p + exp (-p)) * pair p x := by
  unfold pair
  push_cast
  rw [mul_add,mul_sub,mul_one,neg_add,neg_sub,sub_eq_add_neg,sub_eq_add_neg]
  simp only [exp_add]
  ring

theorem weight_step (p : ℝ) (x : Point) :
    weight p (x + e₁) + weight p (x - e₁) + weight p (x + e₂) + weight p (x - e₂)
    = 2 * (exp p + exp (-p)) * weight p x := by
  simp only [weight,e₁,e₂,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,add_zero,sub_zero]
  rw [← add_mul, pair_step, add_assoc ( _ * _) (_*_) (_*_), ← mul_add, pair_step]
  ring

theorem exp_pair {t : ℝ} (h : |t| ≤ 1) :
    exp t + exp (-t) ≤ 2*exp (2*t^2) := by
  have h₁ := (abs_le.mp (exp_bound h (n:=2) (by decide))).2
  have h₂ := (abs_le.mp (exp_bound (show |-t| ≤ 1 by rwa [abs_neg]) (n:=2) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial, sq_abs] at h₁ h₂
  nlinarith [add_one_le_exp (2*t^2), sq_nonneg t]

def energy (u : Field) (h : Point) (k : ℕ) (x : Point) :=
  4 * (u x)^2 + k * (u (x+h)-u x)^2

private theorem variance {a b c d m : ℝ} (he : a+b+c+d = 4*m) :
    4*m^2 + (a-m)^2 + (b-m)^2 + (c-m)^2 + (d-m)^2 = a^2+b^2+c^2+d^2 := by
  linear_combination -2*m*he

theorem energy_step {u : Field} (hu : Harmonic u) {h : Point} (hh : h=e₁ ∨ h=e₂)
    (k : ℕ) (x : Point) :
    4 * energy u h (k+1) x ≤ energy u h k (x+e₁) + energy u h k (x-e₁)
      + energy u h k (x+e₂) + energy u h k (x-e₂) := by
  have basic := variance (hu x)
  have H : 4*(u x)^2 + (u (x+h) - u x)^2 ≤
      (u (x+e₁))^2 + (u (x-e₁))^2 + (u (x+e₂))^2 + (u (x-e₂))^2 := by
    rw [← basic]
    rcases hh with rfl|rfl <;> nlinarith [sq_nonneg (u (x+e₁) - u x),
      sq_nonneg (u (x-e₁) - u x), sq_nonneg (u (x+e₂) - u x), sq_nonneg (u (x-e₂) - u x)]
  let v : Field := fun z => u (z+h) - u z
  have hv : Harmonic v := hu.diff h
  have H' : 4*(v x)^2 ≤ (v (x+e₁))^2 + (v (x-e₁))^2 + (v (x+e₂))^2 + (v (x-e₂))^2 := by
    rw [← variance (hv x)]
    exact le_trans (le_trans (le_trans (le_add_of_nonneg_right (sq_nonneg _))
      (le_add_of_nonneg_right (sq_nonneg _))) (le_add_of_nonneg_right (sq_nonneg _)))
      (le_add_of_nonneg_right (sq_nonneg _))
  have H'' := mul_le_mul_of_nonneg_left H' (Nat.cast_nonneg (α:=ℝ) k)
  unfold energy
  rw [Nat.cast_add_one]
  dsimp only [v] at H''
  linarith only [H,H'']

def Envelope (u : Field) (p M : ℝ) : Prop :=
  ∀ x, |u x| ≤ M * exp (p * rad x)

theorem energy_bound {u : Field} (hu : Harmonic u) {h : Point} (hh : h=e₁ ∨ h=e₂)
    {p M : ℝ} (hp : 0 ≤ p) (hsmall : 2*p ≤ 1)
    (hen : Envelope u p M) (k : ℕ) (x : Point) :
    energy u h k x ≤ 4*M^2 * exp (k*(2*(2*p)^2)) * weight (2*p) x := by
  induction k generalizing x with
  | zero =>
    simp only [energy, Nat.cast_zero, zero_mul, add_zero, exp_zero, mul_one]
    have h₀ := pow_le_pow_left₀ (abs_nonneg (u x)) (hen x) 2
    rw [sq_abs, mul_pow, ← exp_nat_mul, Nat.cast_ofNat, ← mul_assoc] at h₀
    nlinarith only [h₀, mul_le_mul_of_nonneg_left
      (weight_est (show 0 ≤ 2*p by positivity) x).1 (sq_nonneg M)]
  | succ k ih =>
    have A := le_trans (energy_step hu hh k x)
      (add_le_add (add_le_add (add_le_add (ih (x+e₁)) (ih (x-e₁))) (ih (x+e₂))) (ih (x-e₂)))
    rw [← mul_add, ← mul_add, ← mul_add, weight_step] at A
    have hp' : |2*p| ≤ 1 := by rwa [abs_of_nonneg (show 0 ≤ 2*p by positivity)]
    rw [Nat.cast_add_one, add_mul, one_mul, exp_add]
    have B := mul_le_mul_of_nonneg_left (exp_pair hp')
      (show 0 ≤ 4*M^2*exp ((k:ℝ)*(2*(2*p)^2))*weight (2*p) x
        from mul_nonneg (by positivity) (weight_pos _ _).le)
    linarith only [A,B]

end PlanarHarmonic
