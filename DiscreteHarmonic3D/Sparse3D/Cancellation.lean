import Sparse3D.Filters
import Sparse3D.Threshold
import Sparse3D.Limit

/-! Uniform filter cancellation implies the full qualitative local cover,
with quadratic mass on every selected plane. The six factors act at the
actual lattice scale. No layer density or counting estimate is assumed. -/
namespace Sparse3D
namespace ShiftCount
open Finset Filter
open scoped Classical Topology
noncomputable section

def scale (M R : ℕ) := R/(1000*M)

def Cancels (M R : ℕ) (u : Field) : Prop :=
  ∀ a : Seed (scale M R), ∃ w : Dir → Choice M → ℂ,
    ∀ p ∈ box R, chain a w (univ : Finset Dir).toList u p = 0

lemma scale_bounds {M R : ℕ} (hm : 0 < M) (hr : 1000*M ≤ R) :
    12*M*scale M R ≤ R ∧ R ≤ (2000*M)*scale M R := by
  have h := Nat.mul_div_le R (1000*M)
  have he : R < (scale M R+1)*(1000*M) := by
    rw [← Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.lt_succ_self _
  have hh : 1 ≤ scale M R := by
    rw [scale,Nat.le_div_iff_mul_le (by omega),one_mul]
    exact hr
  change 1000*M*scale M R ≤ R at h
  have h' := Nat.mul_le_mul_left M hh
  constructor <;> nlinarith

/-- Single-scale version. This result only uses sparsity and the
cancellation identity. The input field may be arbitrary. -/
theorem cover_from_cancellation {M R A : ℕ} {u : Field}
    (hm : 0 < M) (hr : 1000*M ≤ R) (hbig : budget M*A*(2000*M)^3 < R)
    (hb : (suppIn u (30*R)).card ≤ A*R^2) (h : Cancels M R u) :
    ∃ P : Finset Plane, P.card ≤ 6*(budget M*A*(2000*M)^2) ∧
      FamilyCovers P R u ∧
      (∀ l ∈ P, R^2 ≤ ((2000*M)^2*budget M)*((suppIn u (2*R)).filter (On l)).card) := by
  obtain ⟨hs,ht⟩ := scale_bounds hm hr
  have ha := (card_le_card (supp_mono u (show 2*(R:ℤ) ≤ 30*R by omega))).trans hb
  apply extract (supp_mono u (show (R:ℤ) ≤ 2*R by omega)) ha hbig ht
  intro p hp
  apply forces_from_chain hm hs hp
  intro a
  obtain ⟨w,hw⟩ := h a
  exact ⟨w,hw p (mem_filter.mp hp).1⟩

/-- This hypothesis is the remaining algebraic input in the filter
step. The weights must work at every site simultaneously. The user
does not have to assume a plane, a density or a probability estimate. -/
def CancellationInput : Prop :=
  ∀ A : ℕ, ∃ M N₀ : ℕ, 0 < M ∧ ∀ R : ℕ, N₀ ≤ R → ∀ u : Field,
    HarmonicIn (30*R-1) u → (suppIn u (30*R)).card ≤ A*R^2 → Cancels M R u

theorem local_of_cancellation (h : CancellationInput) : LocalInverse := by
  intro A
  obtain ⟨M,N₀,hm,hc⟩ := h A
  refine ⟨6*(budget M*A*(2000*M)^2),N₀+1000*M+budget M*A*(2000*M)^3+1,?_⟩
  intro R hr u hu hb
  obtain ⟨P,hp,hh,_⟩ := cover_from_cancellation hm (by omega) (by omega)
    hb (hc R (by omega) u hu hb)
  exact ⟨P,hp,hh⟩

theorem consequences (h : CancellationInput) :
    (∀ u, Harmonic u → ((Sparse u ↔ ∃ P, GlobalCover P u) ∧
      ((∃ P, GlobalCover P u) ↔ Algebraic.Proper u))) ∧
    (Tendsto (fun n : ℕ => (m3 n:ℝ)/(2*n+1:ℝ)^2) atTop (𝓝 1)) ∧
    (∀ A : ℝ, 0 < A → ∃ C : ℕ, ∀ᶠ R : ℕ in atTop, ∀ u : Field,
      HarmonicIn (30*R-1) u → ((suppIn u (30*R)).card:ℝ) ≤ A*R^2 →
      ∃ W : Finset Plane, W.card ≤ ⌊A/3480⌋₊ ∧ FamilyCovers W R u ∧
        (Sharp.holes W u R).card ≤ C*R) := by
  have ht := local_of_cancellation h
  exact ⟨fun _ hu => global_equivalence ht hu,m3_limit ht,sharp_count ht⟩

end
end ShiftCount
end Sparse3D
