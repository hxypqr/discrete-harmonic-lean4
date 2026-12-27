import PlanarHarmonic.Global

/-! # Unconditional sign density at any prescribed polynomial growth order
The proof uses dilation of exponential envelopes. It needs neither
the classification of polynomial-growth functions nor any detection input.
-/
noncomputable section
namespace PlanarHarmonic
open Real Filter

def PolynomialGrowth (u : Field) (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, |u x| ≤ C * (1 + (rad x:ℝ))^d

private lemma algebraic_to_exp (t : ℝ) (ht : 0 ≤ t) (d N : ℕ) (hn : 0 < N) :
    (1+t)^d ≤ (((d:ℝ)+1)*N)^d * exp ((N:ℝ)⁻¹*t) := by
  let q := ((d:ℝ)+1)*N
  have hq₁ : 1 ≤ q := one_le_mul_of_one_le_of_one_le (by simp) (by exact_mod_cast hn)
  have hq : 0 < q := by linarith
  have he : 1+t ≤ q * exp (t/q) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (t/q)) hq.le
    rw [mul_add, mul_div_cancel₀ _ hq.ne',mul_one] at h
    linarith
  calc
    (1+t)^d ≤ (q * exp (t/q))^d := pow_le_pow_left₀ (by positivity) he _
    _ = q^d * exp (d * (t/q)) := by rw [mul_pow,exp_nat_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le d)
      rw [exp_le_exp,←mul_div_assoc,div_le_iff₀ hq]
      have hN : (0:ℝ)<N := by exact_mod_cast hn
      unfold q
      field_simp
      nlinarith

theorem PolynomialGrowth.envelopes {u : Field} {d : ℕ} (h : PolynomialGrowth u d) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → Envelope u (N:ℝ)⁻¹ (C * (N:ℝ)^d) := by
  obtain ⟨C,hc,hg⟩ := h
  refine ⟨C*((d:ℝ)+1)^d,by positivity,?_⟩
  intro N hn x
  refine (hg x).trans ((mul_le_mul_of_nonneg_left
    (algebraic_to_exp (rad x) (by positivity) d N hn) hc.le).trans_eq ?_)
  rw [mul_pow];ring

private theorem downshift {u : Field} (hu : Harmonic u) (hne : ¬Constant u)
    {N B : ℕ} (hn : 0 < N) (hbad : ¬∃ M, NearPeak u N B M)
    {A L : ℝ} (ha : 0 < A) (hb : 2*A ≤ (B:ℝ)/2)
    (hen : Envelope u ((2*N:ℕ):ℝ)⁻¹ L) : Envelope u (N:ℝ)⁻¹ (L/A) := by
  have hL : 0 ≤ L := by simpa only [rad_zero,Nat.cast_zero,mul_zero,exp_zero,mul_one]
    using (abs_nonneg _).trans (hen 0)
  have hN : (0:ℝ)<N := by exact_mod_cast hn
  have hi : ((2*N:ℕ):ℝ)⁻¹ ≤ (N:ℝ)⁻¹ := by
    rw [←one_div,←one_div]
    exact one_div_le_one_div_of_le hN (by push_cast; linarith)
  have H : Envelope u (N:ℝ)⁻¹ L := by
    intro x
    refine (hen x).trans ?_
    gcongr
  have hw : ∃ w, 0 * exp ((N:ℝ)⁻¹ * rad w) < |u w| := by
    obtain ⟨w,hw⟩ := large_value hu hne 0
    exact ⟨w, by simpa using hw⟩
  obtain ⟨M,hm,hM,x,hx⟩ := weighted_peak H le_rfl hw
  have hx' : B*N < rad x := by
    by_contra! hr
    exact hbad ⟨M,hM,x,hr,(le_mul_of_one_le_right (by positivity : 0 ≤ M/2)
      (one_le_exp (by positivity))).trans hx.le⟩
  have he : exp ((N:ℝ)⁻¹ * rad x) =
      exp (((2*N:ℕ):ℝ)⁻¹ * rad x) * exp (((2*N:ℕ):ℝ)⁻¹ * rad x) := by
    rw [←exp_add]
    push_cast
    congr 1
    field_simp
    ring
  rw [he,←mul_assoc] at hx
  have hbound := lt_of_mul_lt_mul_right (hx.trans_le (hen x)) (exp_pos _).le
  have hbig : 2*A ≤ exp (((2*N:ℕ):ℝ)⁻¹ * rad x) := by
    refine hb.trans (le_trans ?_ (add_one_le_exp _))
    refine le_trans ?_ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    rw [le_inv_mul_iff₀ (by positivity)]
    push_cast
    have h₁ : (B:ℝ)*N < rad x := by exact_mod_cast hx'
    linarith
  have hm' : M ≤ L/A := by
    rw [le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left hbig hm.le]
  exact fun y => (hM y).trans (mul_le_mul_of_nonneg_right hm' (exp_pos _).le)

theorem polynomial_peaks {u : Field} {d B : ℕ} (hu : Harmonic u) (hne : ¬Constant u)
    (hg : PolynomialGrowth u d) (hb : 2*(2*2^d:ℝ) ≤ (B:ℝ)/2)
    (P : ℕ) (hp : 1 ≤ P) (J : ℕ) :
    ∃ n ≥ J, ∃ M, NearPeak u (P*n) B M := by
  obtain ⟨C,hc,hg'⟩ := hg.envelopes
  by_contra! hbad
  have step : ∀ k n : ℕ, J ≤ n → 0 < n →
      Envelope u ((P*n:ℕ):ℝ)⁻¹ (C*((P*n:ℕ):ℝ)^d / 2^k) := by
    intro k
    induction k with
    | zero =>
      intro n _ hn
      rw [pow_zero,div_one]
      exact hg' _ (by positivity)
    | succ k ih =>
      intro n hj hn
      have H := ih (2*n) (by omega) (by omega)
      rw [show P*(2*n)=2*(P*n) by ring] at H
      have h' := downshift hu hne (by positivity : 0<P*n) (B:=B)
        (by rintro ⟨M,hM⟩; exact hbad n hj M hM) (by positivity) hb H
      convert h' using 1
      push_cast
      rw [mul_pow (2:ℝ),pow_succ]
      field_simp
  obtain ⟨w,hw⟩ := large_value hu hne 0
  rw [zero_mul] at hw
  let N := P*(J+1)
  let X := C * (N:ℝ)^d * exp ((N:ℝ)⁻¹ * rad w)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (X/|u w|) (by norm_num : (1:ℝ)<2)
  have he := step k (J+1) (by omega) (by omega) w
  change |u w| ≤ C * (N:ℝ)^d / 2^k * exp ((N:ℝ)⁻¹ * rad w) at he
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at he
  rw [div_lt_iff₀ hw] at hk
  unfold X at hk
  linarith

theorem polynomial_density (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u → ¬Constant u →
      PolynomialGrowth u d → ∀ a b : ℝ, Common u a b c := by
  obtain ⟨B,hB⟩ := exists_nat_gt (8*(2:ℝ)^d)
  have hb : 1 ≤ B := by
    have : (0:ℝ) < B := lt_trans (by positivity) hB
    exact_mod_cast this
  obtain ⟨c,hc,h⟩ := slow_common_frequently B hb
  exact ⟨c,hc, fun u hu hne hg => h u hu hne (polynomial_peaks hu hne hg (by linarith))⟩

theorem polynomial_one_sided (d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : Field, Harmonic u → PolynomialGrowth u d →
      (∀ᶠ n in atTop, Many (1-ε) n (fun x => 0 ≤ u x)) → Constant u := by
  obtain ⟨c,hc,h⟩ := polynomial_density d
  exact ⟨c/2,by positivity,fun u hu hg =>
    sparse_one_side (by linarith : c/2 < c) (fun hne => h u hu hne hg 0 0)⟩

end PlanarHarmonic
