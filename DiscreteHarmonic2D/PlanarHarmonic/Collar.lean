import PlanarHarmonic.Patch
import PlanarHarmonic.CollarFactor
import PlanarHarmonic.CollarDrift

/-! Uniform interior estimates with a collar of width ⌊r/20⌋. -/
noncomputable section
namespace PlanarHarmonic.Packet
open Real Characters Finset Critical Coercivity
set_option maxHeartbeats 1200000

namespace CollarBounds

/-- A common constant for all three square-sum estimates. -/
theorem coefficient (H J : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ 400^2*factorCap H J ≤ K^2 ∧
      energyCap H J ≤ wt (-1120)*K^2 := by
  let K := max 1 (max (400^2*factorCap H J) (energyCap H J/wt (-1120)))
  have hk : 1 ≤ K := le_max_left _ _
  have hk' : K ≤ K^2 := by nlinarith
  have h₁ := (le_max_right 1 (max (400^2*factorCap H J) (energyCap H J/wt (-1120)))).trans hk'
  obtain ⟨hf,he⟩ := max_le_iff.mp h₁
  exact ⟨K,hk,hf,by rw [mul_comm];exact (div_le_iff₀ (wt_pos _)).mp he⟩

/-- The radius hypothesis leaves room both for two spline transitions
and for the four extra lattice layers in the local bound. -/
theorem width {t : ℝ} {r : ℕ} (ht : t ≤ 1) (hr : 1000 ≤ t*r) :
    ∃ n : ℕ, 0 < n ∧ 4*n+4 ≤ r/20 ∧ 1/(n:ℝ) ≤ t ∧ 1/(n:ℝ) ≤ 400/r := by
  have hr₀ : 1000 ≤ r := by
    exact_mod_cast hr.trans (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) r) ht)
  let n := r/200
  have hn : 0 < n := by unfold n; omega
  have hr' : 0 < r := by omega
  have hv : 1/(n:ℝ) ≤ 400/r := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (show r ≤ 400*n by unfold n;omega)
  refine ⟨n,hn,by unfold n;omega,hv.trans ?_,hv⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem scale_factor {K t H J d r : ℝ} (hh : 0 ≤ H) (hj : 0 ≤ J)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hdr : d ≤ 400/r) (hk : 400^2*factorCap H J ≤ K^2) :
    factorCap H J*(t*d)^2 ≤ (K*t/r)^2 := by
  have hp : 0 ≤ factorCap H J := by unfold factorCap energyCap costCap;positivity
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht hd)
    (mul_le_mul_of_nonneg_left hdr ht) 2) hp
  apply hs.trans
  apply le_trans _ (le_of_eq (show K^2*(t/r)^2=(K*t/r)^2 by ring))
  exact le_trans (le_of_eq (by ring :
    factorCap H J*(t*(400/r))^2 = 400^2*factorCap H J*(t/r)^2))
    (mul_le_mul_of_nonneg_right hk (sq_nonneg _))

end CollarBounds
open CollarBounds

theorem collar_exists {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ u b θ ψ : ℝ, |u| ≤ |b| → |u|+|b| ≤ 1120 →
      Regular ε u b → Mode u b θ ψ → ∀ r : ℕ, 1000 ≤ |sin θ| *r → Collar K u b θ ψ r := by
  let H := 2*cosh 1120
  let J := 2*H/√(cosh ε-1)
  have hh : 0 ≤ H := mul_nonneg (by norm_num) (cosh_pos _).le
  have hj : 0 ≤ J := by unfold J;positivity
  obtain ⟨K,hK,hK₁,hK₂⟩ := coefficient H J
  refine ⟨K,hK,?_⟩
  intro u b θ ψ _ ht hreg hz r hr
  have hm : mass u b ≤ H := mass_cap ht
  have hs : |sinh u|+|sinh b| ≤ J* |sin θ| := drift_cap he hreg hz hm
  obtain ⟨n,hn,hn',hd,hd'⟩ := width (abs_sin_le_one θ) hr
  have hf : localFactor u b (1/n) ≤ (K* |sin θ|/r)^2 :=
    (factor_cap hm hs hj (by positivity) hd).trans
      (scale_factor hh hj (abs_nonneg _) (by positivity) hd' hK₁)
  have ha : cost u b (1/n)+2*(mass u b-2) ≤ wt (-1120)*(K* |sin θ|)^2 := by
    apply (energy_cap hm hs hj (by positivity) hd).trans
    rw [mul_pow K,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hK₂ (sq_nonneg _)
  constructor
  · intro g hg s
    apply (local_estimate s n hn hg hz.1).1.trans
    exact enlarge_squared (by omega) hf (sq_nonneg _)
  · intro g hg s
    apply (local_estimate s n hn hg hz.1).2.trans
    exact enlarge_squared (by omega) hf (sq_nonneg _)
  · intro g hg s
    apply (mul_le_mul_iff_right₀ (wt_pos (-1120))).mp
    apply (drift_energy (by linarith [abs_nonneg b]) hg s n hn).trans
    rw [←mul_assoc]
    exact enlarge_squared (by omega) ha (mul_nonneg (wt_pos _).le (sq_nonneg _))

end PlanarHarmonic.Packet
