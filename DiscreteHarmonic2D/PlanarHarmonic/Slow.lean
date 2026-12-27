import PlanarHarmonic.Barrier

/-! # Sign counts near weighted maxima
A peak of height M/2 under the bound M exp(|x|₁/N), at distance at most
B N, forces large squares of both signs. Constants here depend on B alone.
-/
noncomputable section
namespace PlanarHarmonic
open Real Finset

theorem count_square {P : Point → Prop} [DecidablePred P] {x : Point} {n m : ℕ}
    (hx : rad x + 2*n ≤ m)
    (h : ∀ z, rad z ≤ 2*n → P (x+z)) :
    (2*n+1)^2 ≤ count m P := by
  rw [← card_square, count]
  apply card_le_card_of_injOn (fun z => x+z)
  · intro z hz
    have hz' : rad z ≤ 2*n := by
      simp only [Finset.mem_coe,mem_square] at hz
      unfold rad
      omega
    have ht := (rad_add x z).trans ((Nat.add_le_add_left hz' _).trans hx)
    unfold rad at ht
    exact mem_filter.mpr ⟨(mem_square (x+z) _).mpr (by omega), h z hz'⟩
  · intro z hz w hw
    exact add_left_cancel

theorem count_dilate {P : Point → Prop} [DecidablePred P] {x : Point} {n D : ℕ}
    (hd : 1 ≤ D) (hx : rad x + 2*n ≤ D*n)
    (h : ∀ z, rad z ≤ 2*n → P (x+z)) :
    Many (1/(D:ℝ)^2) (D*n) P := by
  have hr : (1:ℝ) ≤ D := by exact_mod_cast hd
  have h₀ : (0:ℝ) < D := by linarith
  unfold Many
  refine le_trans ?_ (Nat.cast_le.mpr (count_square hx h))
  push_cast
  rw [one_div, inv_mul_le_iff₀ (by positivity), ←mul_pow]
  gcongr
  linarith

private theorem close {u : Field} (hu : Harmonic u)
    {M : ℝ} (hm : 0 < M) {N B : ℕ} (hn : 2 ≤ N) (hb : 1 ≤ B)
    (hen : Envelope u (N:ℝ)⁻¹ M)
    {x y : Point} (hx : rad x ≤ 5*(B*N)) (hy : rad y ≤ 4*N) {C : ℝ} (hc : 0 < C)
    (hsmall : (rad y : ℝ) * 4 * exp (4+10*(B:ℝ)) * C ≤ N) :
    |u (x+y) - u x| ≤ M / C := by
  have hr : (rad x:ℝ)+rad y ≤ N*(10*(B:ℝ)) := by
    exact_mod_cast (by nlinarith [Nat.mul_le_mul_right N hb] : rad x + rad y ≤ N*(10*B))
  refine (oscillation hu hm.le hn hen x y hr).trans ?_
  have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  rw [← mul_div_assoc, div_le_div_iff₀ hN hc]
  nlinarith only [mul_le_mul_of_nonneg_left hsmall hm.le]

def NearPeak (u : Field) (N B : ℕ) (M : ℝ) : Prop :=
  Envelope u (N:ℝ)⁻¹ M ∧ ∃ x, rad x ≤ B*N ∧ M/2 ≤ |u x|

theorem two_peaks {u : Field} (hu : Harmonic u)
    {M : ℝ} (hm : 0 < M) {B K r : ℕ} (hb : 1 ≤ B) (hk : 2 ≤ K) (hr : 0 < r)
    (hk' : 64 * exp (4+10*(B:ℝ)) ≤ K) (hen : NearPeak u (K*r) B M)
    (hzero : |u 0| ≤ M / (32*((B*K:ℕ):ℝ)^2)) :
    (∃ x, rad x ≤ 5*(B*(K*r)) ∧ M / (32*((B*K:ℕ):ℝ)^2) ≤ u x) ∧
    (∃ x, rad x ≤ 5*(B*(K*r)) ∧ u x ≤ -(M / (32*((B*K:ℕ):ℝ)^2))) := by
  obtain ⟨hen,x,hx,hv⟩ := hen
  have hkr : r ≤ K*r := by nlinarith
  have hn : 2 ≤ K*r := by nlinarith
  have hx' : rad x ≤ 5*(B*(K*r)) := by omega
  have ho : ∀ y, rad y < 4*r → |u (x+y)-u x| ≤ M/4 := by
    intro y hy
    apply close hu hm hn hb hen hx' (by omega) (by norm_num)
    rw [Nat.cast_mul]
    have hy' : (rad y:ℝ) ≤ 4*(r:ℝ) := by exact_mod_cast hy.le
    nlinarith only [mul_le_mul_of_nonneg_right hy' (exp_pos (4+10*(B:ℝ))).le,
      mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α:=ℝ) r)]
  have hs : 0 < B*K := by positivity
  have hS : (1:ℝ) ≤ ((B*K:ℕ):ℝ) := by exact_mod_cast hs
  have he : M/(32*((B*K:ℕ):ℝ)^2) = (M/4)/(8*((B*K:ℕ):ℝ)^2) := by ring
  have hle : M/(32*((B*K:ℕ):ℝ)^2) ≤ M/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ ((B*K:ℕ):ℝ)^2 by nlinarith) hm.le]
  rw [← Nat.mul_assoc] at hx
  rcases le_abs.mp hv with hp|hp
  · refine ⟨⟨x,hx',hle.trans hp⟩, ?_⟩
    rw [← Nat.mul_assoc B K r,he]
    apply opposite hu (by positivity) hr hs hx
    · intro z hz; linarith [(abs_le.mp (ho z hz)).1]
    · rw [← he]; exact (le_abs_self _).trans hzero
  · refine ⟨?_, ⟨x,hx',by linarith⟩⟩
    have h' := opposite (hu.flip 0) (by positivity : 0 < M/4) hr hs hx
      (fun z hz => by linarith [(abs_le.mp (ho z hz)).2])
      (by rw [← he, zero_sub]; exact (neg_le_abs _).trans hzero)
    obtain ⟨z,hz,hw⟩ := h'
    rw [← Nat.mul_assoc B K r]
    exact ⟨z,hz, by linarith⟩

theorem low_slope_density (B : ℕ) (hb : 1 ≤ B) :
    ∃ K L : ℕ, 2 ≤ K ∧ 1 ≤ L ∧
      ∀ {u : Field} {a b M : ℝ} {n : ℕ}, Harmonic u → 0 < n → 0 < M →
      NearPeak u (K*(L*n)) B M →
      |u 0| + |a| + |b| < M / (64*((B*K:ℕ):ℝ)^2) →
      Both u a b (1/((10*B*K*L:ℕ):ℝ)^2) ((10*B*K*L)*n) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max 2 (64 * exp (4+10*(B:ℝ))))
  obtain ⟨hK₁,hK₂⟩ := max_lt_iff.mp hK
  have hk : 2 ≤ K := by exact_mod_cast hK₁.le
  let T := 64*((B*K:ℕ):ℝ)^2
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 (8 * exp (4+10*(B:ℝ))*T))
  obtain ⟨hL₁,hL₂⟩ := max_lt_iff.mp hL
  have hl : 1 ≤ L := by exact_mod_cast hL₁.le
  refine ⟨K,L,hk,hl,?_⟩
  intro u a b M n hu hn hm he h₀
  have ht' : M/(32*((B*K:ℕ):ℝ)^2) = 2*(M/T) := by unfold T; ring
  change |u 0| + |a| + |b| < M / T at h₀
  have hzero : |u 0| ≤ M / (32*((B*K:ℕ):ℝ)^2) := by
    rw [ht']; linarith [abs_nonneg a,abs_nonneg b,abs_nonneg (u 0)]
  obtain ⟨⟨x,hx,hv⟩,⟨y,hy,hw⟩⟩ :=
    two_peaks hu hm hb hk (by positivity : 0 < L*n) hK₂.le he hzero
  rw [ht'] at hv hw
  have hn' : n ≤ K*(L*n) := by
    exact le_trans (by nlinarith : n ≤ L*n) (Nat.le_mul_of_pos_left _ (by omega))
  have hn'' : 2 ≤ K*(L*n) := by nlinarith [show 0 < L*n by positivity]
  have osc : ∀ w, rad w ≤ 5*(B*(K*(L*n))) → ∀ z, rad z ≤ 2*n →
      |u (w+z)-u w| ≤ M / T := by
    intro w hw' z hz
    apply close hu hm hn'' hb he.1 hw' (by omega) ht
    have hz' : (rad z:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hz
    have hle : L*n ≤ K*(L*n) := Nat.le_mul_of_pos_left _ (by omega)
    refine le_trans ?_ (Nat.cast_le.mpr hle)
    rw [Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hz' (show 0 ≤ exp (4+10*(B:ℝ))*T by positivity),
      mul_le_mul_of_nonneg_right hL₂.le (Nat.cast_nonneg (α:=ℝ) n)]
  have hr : ∀ w, rad w ≤ 5*(B*(K*(L*n))) → rad w + 2*n ≤ 10*B*K*L*n := by
    intro w hw'
    have hbn : n ≤ B*(K*(L*n)) := hn'.trans (by nlinarith)
    rw [show 10*B*K*L*n=10*(B*(K*(L*n))) by ring]; omega
  have hd : 1 ≤ 10*B*K*L := by change 0 < 10*B*K*L; positivity
  constructor
  · apply count_dilate hd (hr y hy)
    intro z hz
    linarith [(abs_le.mp (osc y hy z hz)).2, neg_le_abs a, abs_nonneg (u 0), abs_nonneg b]
  · apply count_dilate hd (hr x hx)
    intro z hz
    linarith [(abs_le.mp (osc x hx z hz)).1, le_abs_self b, abs_nonneg (u 0), abs_nonneg a]

end PlanarHarmonic
