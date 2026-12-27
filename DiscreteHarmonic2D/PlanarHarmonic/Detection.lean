import PlanarHarmonic.Slow
import PlanarHarmonic.Shell

/-! # Passing from the two local estimates to global sign density
This uses the origin-centered restriction of LD. The distance in the
envelope is the taxicab distance, so using the Euclidean version only
costs a fixed factor in the allowable upper slope and in q.
-/
noncomputable section
namespace PlanarHarmonic
open Real

def Detection (T d : ℝ) (B D : ℕ) : Prop :=
  ∀ (v : Field), Harmonic v → ∀ (p m : ℝ) (s : ℕ), 0 < p → p ≤ T → 0 < m →
    (B:ℝ) ≤ p*s →
    (∀ x ∈ square (D*s), |v x| ≤ m * exp (p * rad x)) →
    (∃ x, rad x ≤ s ∧ m * exp (p/4 * s) < |v x|) →
    Many d (D*s) (fun x => v x < 0)

def Absent (u : Field) (a b c : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ¬Both u a b c n

private theorem gap_exp {p t : ℝ} (h : 12 ≤ p*t) :
    4*exp (p/4*t) ≤ exp (p/2*t) := by
  have : 4 ≤ exp (p/4*t) := by linarith [add_one_le_exp (p/4*t)]
  calc
    _ ≤ exp (p/4*t)*exp (p/4*t) := mul_le_mul_of_nonneg_right this (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem no_large_peak {u : Field} (hu : Harmonic u) {a b c T d : ℝ} {B D N : ℕ}
    (hd : Detection T d B D) (hb : 12 ≤ B) (hD : 1 ≤ D)
    (hc : c ≤ d) (habs : Absent u a b c N)
    {p M : ℝ} (hp : 0 < p) (ht : p ≤ T) (hm : 1+|a|+|b| ≤ M)
    (hen : Envelope u p M) (x : Point) (hx : N ≤ rad x) (hbig : (B:ℝ) ≤ p*rad x) :
    |u x| ≤ M * exp (p/2 * rad x) := by
  by_contra! hpeak
  have hm' : 0 < M := by linarith [abs_nonneg a, abs_nonneg b]
  have h₁ : 12 ≤ p*rad x := le_trans (by exact_mod_cast hb) hbig
  have hg := mul_le_mul_of_nonneg_left (gap_exp h₁) hm'.le
  have h₂ : 1 ≤ exp (p/4*rad x) := one_le_exp (by positivity)
  have key : 2*M*exp (p/4*rad x)+M < |u x| := by
    nlinarith only [hpeak,hg,le_mul_of_one_le_right hm'.le h₂, hm']
  have aux : ∀ v : Field, Harmonic v →
      (∀ w, |v w| ≤ |u w|+M) → |u x| ≤ |v x|+M →
      Many c (D*rad x) (fun w => v w < 0) := by
    intro v hv h₃ h₄
    apply Many.weaken _ hc
    apply hd v hv p (2*M) (rad x) hp ht (by positivity) hbig
    · intro w _
      linarith [h₃ w,hen w,le_mul_of_one_le_right hm'.le (one_le_exp
        (by positivity : 0 ≤ p * rad w))]
    · exact ⟨x,le_rfl,by linarith⟩
  apply habs (D*rad x) (hx.trans (Nat.le_mul_of_pos_left _ hD))
  constructor
  · have ha := aux (fun w => u w - a) (hu.shift a)
      (fun w => by linarith [abs_sub (u w) a,abs_nonneg b])
      (by linarith [abs_sub_abs_le_abs_sub (u x) a,abs_nonneg b])
    simpa only [sub_neg] using ha
  · have hbb := aux (fun w => b - u w) (hu.flip b)
      (fun w => by linarith [abs_sub b (u w),abs_nonneg a])
      (by linarith [abs_sub_abs_le_abs_sub (u x) b,abs_sub_comm (u x) b,abs_nonneg a])
    simpa only [sub_neg] using hbb

theorem halve_envelope {u : Field} (hu : Harmonic u) {a b c T d : ℝ} {B D N : ℕ}
    (hd : Detection T d B D) (hb : 12 ≤ B) (hD : 1 ≤ D)
    (hc : c ≤ d) (habs : Absent u a b c N)
    {p M : ℝ} (hp : 0 < p) (ht : p ≤ T) (hm : 1+|a|+|b| ≤ M)
    (hen : Envelope u p M) :
    ∃ M', 1+|a|+|b| ≤ M' ∧ Envelope u (p/2) M' := by
  have hm' : 0 < M := by linarith [abs_nonneg a,abs_nonneg b]
  have he : M ≤ M*exp ((B:ℝ) + p*N) :=
    le_mul_of_one_le_right hm'.le (one_le_exp (by positivity))
  refine ⟨_, hm.trans he, ?_⟩
  intro x
  by_cases hlo : p * rad x ≤ (B:ℝ)+p*N
  · exact ((hen x).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hlo) hm'.le)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
  · have hx : N ≤ rad x := by
      by_contra! hh
      have hh' : (rad x:ℝ) < N := by exact_mod_cast hh
      nlinarith
    have hg : (B:ℝ) ≤ p*rad x := by nlinarith
    exact (no_large_peak hu hd hb hD hc habs hp ht hm hen x hx hg).trans
      (mul_le_mul_of_nonneg_right he (exp_pos _).le)

theorem all_slopes {u : Field} (hu : Harmonic u) {a b c T d : ℝ} {B D N : ℕ}
    (hd : Detection T d B D) (hb : 12 ≤ B) (hD : 1 ≤ D)
    (hc : c ≤ d) (habs : Absent u a b c N)
    (ht : 0 < T) {M : ℝ} (_hm : 0 < M) (hen : Envelope u T M) (p : ℝ) (hp : 0 < p) :
    ∃ M' : ℝ, 0 < M' ∧ Envelope u p M' := by
  have hk : ∀ k : ℕ, ∃ m, 1+|a|+|b| ≤ m ∧ Envelope u (T/(2^k)) m := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero,div_one]
      exact ⟨max (1+|a|+|b|) M, le_max_left _ _, fun x => (hen x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)⟩
    | succ k ih =>
      obtain ⟨m,h₁,h₂⟩ := ih
      rw [pow_succ, ←div_div]
      exact halve_envelope hu hd hb hD hc habs (by positivity)
        (div_le_self ht.le (one_le_pow₀ (by norm_num))) h₁ h₂
  obtain ⟨k,hk'⟩ := pow_unbounded_of_one_lt (T/p) (by norm_num : (1:ℝ) < 2)
  have htp : T/2^k ≤ p := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hp).mp hk']
  obtain ⟨m,h₁,h₂⟩ := hk k
  have hm' : 0 < m := by linarith [abs_nonneg a,abs_nonneg b]
  refine ⟨m,hm',?_⟩
  intro x
  refine (h₂ x).trans ?_
  gcongr

end PlanarHarmonic
