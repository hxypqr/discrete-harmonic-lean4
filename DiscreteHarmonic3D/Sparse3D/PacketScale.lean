import Sparse3D.Ports

/-! Finite two-layer estimate and the contradiction scale.
The finite estimate requires only a nonempty isolated cluster of active sites.
-/
noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling


def layers (i : Fin 3) (p q : Lattice) : Prop :=
  entry q i = entry p i ∨ entry q i = entry p i + 1

/-- Weak local form of the two-layer propagation lemma. Using a cube
for the lateral buffer and counting all the sites in the large window
only weakens the lower bound. -/
def Packet : Prop :=
  ∀ (u : Field) (R N : ℕ) (i : Fin 3) (p : Lattice) (B : Finset Lattice),
    4 ≤ N → 10*N ≤ R → HarmonicIn (26*R) u → p ∈ B →
    (∀ q ∈ B, q ∈ suppIn u (21*R) ∧ layers i p q) →
    (∀ q ∈ B, ∀ w ∈ suppIn u (22*R), layers i p w →
      w-q ∈ box (4*N+2) → w ∈ B) →
    N^3 ≤ 32 * (suppIn u (26*R)).card

lemma packet_scale {R : ℕ → ℕ} {u : ℕ → Field} (ht : Thin R u)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, 0 < R n ∧ 1 / (R n:ℝ) < ε ∧
      ∃ N : ℕ, 4 ≤ N ∧ 10*N ≤ R n ∧ 12*(N:ℝ)/R n < ε ∧
        32 * (suppIn (u n) (26*R n)).card < N^3 := by
  obtain ⟨d,hd⟩ := exists_nat_gt (12/ε + 10)
  have hd' : 10 < d := by exact_mod_cast (show (10:ℝ) < d by
    linarith [show (0:ℝ) < 12/ε by positivity])
  have hd₀ : 0 < d := by omega
  have hd₁ : 12 < ε * d := by
    rw [mul_comm,← div_lt_iff₀ he]
    linarith
  filter_upwards [ht.1.eventually (eventually_ge_atTop (4*d)),
    ht.2.2 (33*(2*d)^3)] with n hr hs
  let N := R n / d
  have h₀ : 4 ≤ N := (Nat.le_div_iff_mul_le hd₀).mpr hr
  have h₁ : N*d ≤ R n := Nat.div_mul_le_self _ _
  have h₂ : R n < (N+1)*d := (Nat.div_lt_iff_lt_mul hd₀).mp (by unfold N;omega)
  have h₃ : R n ≤ 2*d*N := by nlinarith
  have hR : 0 < R n := by omega
  have hR' : (0:ℝ) < R n := by positivity
  have hε : 12*(N:ℝ) < ε * R n := by
    calc
      _ < ε * d * N := mul_lt_mul_of_pos_right hd₁ (by positivity)
      _ ≤ ε * R n := by
        rw [mul_assoc,mul_comm (d:ℝ)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) he.le
  refine ⟨hR,(div_lt_iff₀ hR').mpr (by linarith [show (4:ℝ) ≤ N by exact_mod_cast h₀]),
    N,h₀,by nlinarith,(div_lt_iff₀ hR').mpr hε,?_⟩
  have h₄ := hs.trans (Nat.pow_le_pow_left h₃ 3)
  rw [mul_pow (2*d) N,mul_comm 33,mul_assoc] at h₄
  have h₅ := le_of_mul_le_mul_left h₄ (show 0 < (2*d)^3 by positivity)
  by_contra! h
  have h₆ : 0 < N^3 := by positivity
  omega

lemma nearby_layers {R : ℕ} {p q : Lattice} {i : Fin 3} (h : layers i p q) :
    |scaled R q i - scaled R p i| ≤ 1 / (R:ℝ) := by
  rw [entry_scaled,entry_scaled,← sub_div]
  rcases h with h|h
  · simp [h]
  · simp [h,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) R)]

end Sparse3D.Blowup
