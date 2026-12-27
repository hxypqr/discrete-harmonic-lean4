import PlanarHarmonic.Detection

/-! # Global analysis and the simultaneous one-sided theorem
The only two unproved inputs to the last result are stated as single-scale
estimates. The low-slope argument is direct and independent of either input.
-/
noncomputable section
namespace PlanarHarmonic
open Filter Real

theorem weighted_peak {u : Field} {p L : ℝ} (h : Envelope u p L)
    {Z : ℝ} (hz : 0 ≤ Z) (hw : ∃ w, Z*exp (p * rad w) < |u w|) :
    ∃ M : ℝ, Z < M ∧ Envelope u p M ∧ ∃ x, M/2*exp (p * rad x) < |u x| := by
  let F : Point → ℝ := fun x => |u x|/exp (p * rad x)
  have hbd : BddAbove (Set.range F) :=
    ⟨L,by rintro _ ⟨x,rfl⟩; exact (div_le_iff₀ (exp_pos _)).mpr (h x)⟩
  let M := sSup (Set.range F)
  have htop (x : Point) : F x ≤ M := le_csSup hbd (Set.mem_range_self x)
  obtain ⟨w,hw⟩ := hw
  have hm : Z < M := lt_of_lt_of_le ((lt_div_iff₀ (exp_pos _)).mpr hw) (htop w)
  refine ⟨M,hm,fun x => (div_le_iff₀ (exp_pos _)).mp (htop x), ?_⟩
  by_contra! hno
  have hle : M ≤ M/2 := by
    apply csSup_le (Set.range_nonempty F)
    rintro _ ⟨x,rfl⟩
    exact (div_le_iff₀ (exp_pos _)).mpr (hno x)
  linarith

theorem large_value {u : Field} (hu : Harmonic u) (hne : ¬Constant u) (Z : ℝ) :
    ∃ w, Z * exp 1 < |u w| := by
  by_contra! h
  exact hne (hu.constant_of_bounded h)

/-- One large threshold works for all sufficiently large reciprocal scales.
This is an unconditional consequence of the lattice harmonic equation. -/
theorem peak_at_scale {u : Field} (hu : Harmonic u) (hne : ¬Constant u) {Z : ℝ} (hz : 0 ≤ Z) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, (∃ L, Envelope u (R:ℝ)⁻¹ L) →
    ∃ M : ℝ, Z < M ∧ Envelope u (R:ℝ)⁻¹ M ∧
      ∃ x, M/2*exp ((R:ℝ)⁻¹ * rad x) < |u x| := by
  obtain ⟨w,hw⟩ := large_value hu hne Z
  refine ⟨rad w+1,?_⟩
  rintro R hr ⟨L,hL⟩
  have hr' : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  apply weighted_peak hL hz
  refine ⟨w,lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hz) hw⟩
  rw [inv_mul_le_iff₀ hr',mul_one]
  exact_mod_cast (show rad w ≤ R by omega)

theorem peak_location {u : Field} (hu : Harmonic u) {a b c T d : ℝ} {B D N R : ℕ}
    (hd : Detection T d B D) (hb : 12 ≤ B) (hD : 1 ≤ D)
    (hc : c ≤ d) (habs : Absent u a b c N) (ht : 1 ≤ T)
    (hr : 1 ≤ R) (hn : N ≤ R) {M : ℝ} (hm : 1+|a|+|b| ≤ M)
    (hen : Envelope u (R:ℝ)⁻¹ M) (hp : ∃ x, M/2*exp ((R:ℝ)⁻¹ * rad x) < |u x|) :
    NearPeak u R B M := by
  obtain ⟨x,hx⟩ := hp
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < R := by linarith
  have hm' : 0 < M := by linarith [abs_nonneg a,abs_nonneg b]
  refine ⟨hen,x,?_, (le_mul_of_one_le_right (by positivity : 0 ≤ M/2)
      (one_le_exp (by positivity))).trans hx.le⟩
  by_contra! hs
  have hxr : N ≤ rad x := hn.trans ((Nat.le_mul_of_pos_left R (show 0 < B by omega)).trans hs.le)
  have hg : (B:ℝ) ≤ (R:ℝ)⁻¹ * rad x := by
    rw [le_inv_mul_iff₀ hr₀, mul_comm]
    exact_mod_cast hs.le
  have p₁ : (R:ℝ)⁻¹ ≤ T := (inv_le_one_of_one_le₀ hr').trans ht
  have hlow := no_large_peak hu hd hb hD hc habs (by positivity) p₁ hm hen x hxr hg
  let w := (R:ℝ)⁻¹ / 2 * rad x
  have hge : 2 ≤ exp w := by
    have hB : (12:ℝ) ≤ B := by exact_mod_cast hb
    unfold w
    linarith [add_one_le_exp ((R:ℝ)⁻¹/2 * rad x)]
  have he : (R:ℝ)⁻¹ * rad x = w + w := by unfold w;ring
  rw [he,exp_add] at hx
  change |u x| ≤ M * exp w at hlow
  nlinarith only [hx,hlow,mul_le_mul_of_nonneg_left hge
    (show 0 ≤ M*exp w by positivity)]

/-- An unconditional low-slope result. For each fixed radius multiple B
this gives a uniform c(B) for all nonconstant harmonic functions with
near-maxima of the indicated kind at every sufficiently small slope. -/
theorem slow_common_frequently (B : ℕ) (hb : 1 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u → ¬Constant u →
      (∀ P : ℕ, 1 ≤ P → ∀ J : ℕ, ∃ n ≥ J, ∃ M : ℝ, NearPeak u (P*n) B M) →
      ∀ a b : ℝ, Common u a b c := by
  obtain ⟨K,L,hk,hl,hd⟩ := low_slope_density B hb
  refine ⟨1/((10*B*K*L:ℕ):ℝ)^2, by positivity, ?_⟩
  intro u hu hne hp a b N
  let Z := (|u 0|+|a|+|b|) * (64*((B*K:ℕ):ℝ)^2)
  obtain ⟨w,hw⟩ := large_value hu hne Z
  obtain ⟨n,hn₀,M,hM⟩ := hp (K*L) (by change 0 < K*L; positivity) (N+rad w+1)
  rw [Nat.mul_assoc] at hM
  let R := K*(L*n)
  have hn : 0 < n := by omega
  have hr : n ≤ R := le_trans (Nat.le_mul_of_pos_left _ hl)
    (Nat.le_mul_of_pos_left _ (show 0<K by omega))
  have hr' : (0:ℝ) < R := by exact_mod_cast (hn.trans_le hr)

  have hm : 0 ≤ M := by simpa only [rad_zero,Nat.cast_zero,mul_zero,exp_zero,mul_one]
    using (abs_nonneg _).trans (hM.1 0)
  have hmw : |u w| ≤ M * exp 1 := by
    refine (hM.1 w).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hm)
    rw [inv_mul_le_iff₀ hr',mul_one]
    exact_mod_cast (show rad w ≤ R by omega)
  have hz := lt_of_mul_lt_mul_right (hw.trans_le hmw) (exp_pos 1).le
  have hmp : 0 < M := lt_of_le_of_lt (by unfold Z; positivity) hz
  refine ⟨(10*B*K*L)*n, le_trans (by omega : N ≤ n)
    (Nat.le_mul_of_pos_left _ (by positivity)), hd hu hn hmp hM ?_⟩
  exact (lt_div_iff₀ (by positivity)).mpr hz

theorem slow_common (B : ℕ) (hb : 1 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u → ¬Constant u →
      (∀ᶠ R in atTop, ∃ M : ℝ, NearPeak u R B M) →
      ∀ a b : ℝ, Common u a b c := by
  obtain ⟨c,hc,h⟩ := slow_common_frequently B hb
  refine ⟨c,hc,?_⟩
  intro u hu hne he
  apply h u hu hne
  obtain ⟨J,hJ⟩ := eventually_atTop.mp he
  intro P hp N
  exact ⟨J+N,by omega,hJ _ (le_trans (by omega : J ≤ J+N) (Nat.le_mul_of_pos_left _ hp))⟩

end PlanarHarmonic

