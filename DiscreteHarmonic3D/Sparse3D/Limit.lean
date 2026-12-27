import Sparse3D.Stable
import Sparse3D.Tiling

namespace Sparse3D
open Finset Filter
open scoped Classical Topology
noncomputable section

theorem boundary_loss (localThm : LocalInverse) (t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∃ L : ℕ, 1 ≤ L ∧ t*L ≤ n ∧
      (2*n+1)^2 ≤ m3 n + 125*L*(2*n+1) := by
  obtain ⟨K,L₀,h⟩ := Tiling.enlarged localThm ((2*(t+31)+1)^2) t
  filter_upwards [eventually_ge_atTop ((t+30)*(L₀+t+31+24*K^2+5*K))] with n hn
  let L := n/(t+30)
  have hl : L₀+t+31+24*K^2+5*K ≤ L := by
    rw [show L = n/(t+30) by rfl,Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact hn
  have hlo : 1 ≤ L := by omega
  have h₁ : (t+30)*L ≤ n := Nat.mul_div_le _ _
  have h₂ : n < (t+30)*(L+1) := by
    rw [mul_comm,← Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.lt_succ_self _
  have hne : 1 ≤ n := by nlinarith
  have hsm : t*L ≤ n := by nlinarith
  have hbg : n ≤ (t+31)*L := by nlinarith
  obtain ⟨u,hu,he⟩ := m3_attained n
  have hb : (suppIn u (((t+30)*L:ℕ):ℤ)).card ≤ (2*(t+31)+1)^2*L^2 := by
    apply (card_le_card (supp_mono u (show (((t+30)*L:ℕ):ℤ) ≤ n by omega))).trans
    rw [he,← mul_pow]
    apply (m3_upper n hne).trans
    rw [pow_two]
    exact Nat.mul_le_mul (by nlinarith) (by nlinarith)
  obtain ⟨P,hp,hc⟩ := h L (by omega) u hu.1 hb
  have hL : L ≤ t*L := by nlinarith
  have hr : 6*(K:ℤ)^2 ≤ ((t*L:ℕ):ℤ) := by
    exact_mod_cast (show 6*K^2 ≤ t*L by omega)
  have hm := centered_lower hu hc hp hr
  rw [show (2*((t*L:ℕ):ℤ)+1).toNat=2*(t*L)+1 by omega] at hm
  have hw : (suppIn u ((t*L:ℕ):ℤ)).card ≤ m3 n :=
    (card_le_card (supp_mono u (show ((t*L:ℕ):ℤ) ≤ n by omega))).trans_eq he
  have hm' : (2*(t*L)+1)^2 ≤ m3 n + L*(2*n+1) :=
    hm.trans (Nat.add_le_add hw (Nat.mul_le_mul (by omega) (by omega)))
  refine ⟨L,hlo,hsm,?_⟩
  have hb' : 2*n+1 ≤ (2*(t*L)+1)+62*L := by nlinarith
  have hi := Nat.mul_le_mul_right ((2*n+1)+(2*(t*L)+1)) hb'
  have hj := Nat.mul_le_mul_left (62*L)
    (show (2*n+1)+(2*(t*L)+1) ≤ 2*(2*n+1) by omega)
  nlinarith

/-- The qualitative local inverse theorem suffices for the sharp
limit. In particular this implication uses no witness-density estimate,
no plane-count theorem and no extra input on polynomial isolation. -/
theorem m3_limit (localThm : LocalInverse) :
    Tendsto (fun n : ℕ => (m3 n:ℝ) / (2*n+1:ℝ)^2) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t,ht⟩ := exists_nat_gt (125/ε)
  have hpos : 0 < (t:ℝ) := (by positivity : 0 < 125/ε).trans ht
  have ht' : 1 ≤ t := Nat.succ_le_iff.mpr (by exact_mod_cast hpos)
  filter_upwards [boundary_loss localThm t ht',eventually_ge_atTop 1] with n hn hn'
  obtain ⟨L,hl,hs,hm⟩ := hn
  have hu : (m3 n:ℝ) ≤ (2*n+1:ℝ)^2 := by
    exact_mod_cast (m3_upper n hn').trans (show (2*n+1)*(2*n) ≤ (2*n+1)^2 by
      rw [pow_two];gcongr;omega)
  have h₁ : (2*n+1:ℝ)^2 ≤ m3 n + 125*L*(2*n+1:ℝ) := by exact_mod_cast hm
  have h₂ : 125*(L:ℝ) < ε*(2*n+1:ℝ) := by
    have he := (div_lt_iff₀ hε).mp ht
    have hlt : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
    have hsl : (t:ℝ)*L ≤ 2*n+1 := by
      exact_mod_cast (show t*L ≤ 2*n+1 by omega)
    nlinarith [mul_lt_mul_of_pos_right he hlt,mul_le_mul_of_nonneg_left hsl hε.le]
  have h₃ := mul_lt_mul_of_pos_right h₂ (by positivity : (0:ℝ)<2*n+1)
  rw [Real.dist_eq,abs_lt]
  have hpow : (0:ℝ)<(2*n+1:ℝ)^2 := by positivity
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hpow]
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hpow]
    nlinarith [mul_pos hε hpow]

end
end Sparse3D
