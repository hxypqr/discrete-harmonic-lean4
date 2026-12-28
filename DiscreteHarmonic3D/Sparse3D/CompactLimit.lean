import Sparse3D.NarrowPower
import Sparse3D.Rectifiable

/-!
# Compact limits on buffered cubes

We use the Vietoris compactness theorem directly for closed lattice
windows. A gap between the two windows avoids all boundary claims.
-/

noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling

lemma coord (x y : E) (i : Fin 3) : |x i - y i| ≤ dist x y := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (x-y) i

lemma scaled_apply (R : ℕ) (p : Lattice) (i : Fin 3) :
    scaled R p i = External.point p i / R := by
  simp [scaled,div_eq_mul_inv,mul_comm]

lemma scaled_box {R : ℕ} {a : ℕ} {p : Lattice} (hr : 0 < R) :
    p ∈ box (a*R) ↔ ∀ i : Fin 3, |scaled R p i| ≤ a := by
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  simp only [scaled_apply,abs_div,abs_of_pos hr',div_le_iff₀ hr',Fin.forall_fin_succ]
  rcases p with ⟨x,y,z⟩
  simp [External.point,abs_le,InBox]
  norm_cast
  omega

lemma scaled_dist_bound {R : ℕ} {p : Lattice} {a : ℕ} (hr : 0 < R)
    (hp : p ∈ box (a*R)) : dist (scaled R p) 0 ≤ (7/4:ℝ) * a := by
  have hc := (scaled_box hr).mp hp
  rw [dist_zero_right,← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (7/4:ℝ)*a),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hb (i : Fin 3) : (scaled R p i)^2 ≤ (a:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc i) _
  nlinarith [hb 0,hb 1,hb 2]

lemma scaled_add (R : ℕ) (p q : Lattice) : scaled R (p+q) = scaled R p + scaled R q := by
  ext i
  rw [PiLp.add_apply,scaled_apply,scaled_apply,scaled_apply]
  fin_cases i <;> simp [External.point,add_div]

lemma dist_add {R : ℕ} {q : Lattice} {L : ℕ} (p : Lattice) (hq : q ∈ box (2*L)) :
    dist (scaled R (p+q)) (scaled R p) ≤ 4*(L:ℝ)/R := by
  have h := unscaled_dist (p := p+q) (q:=p) (L:=L) (by simpa using hq)
  rw [dist_eq_norm,scaled,scaled,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  rw [div_eq_mul_inv,mul_comm _ (R:ℝ)⁻¹]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The Hausdorff topology described in terms of support points. -/
structure Limit (R : ℕ → ℕ) (u : ℕ → Field) (a : ℕ) (Y : Set E) : Prop where
  compact : IsCompact Y
  bound : ∀ y ∈ Y, ∀ i : Fin 3, |y i| ≤ a
  near : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    (∀ y ∈ Y, ∃ p ∈ suppIn (u n) (a*R n), dist (scaled (R n) p) y < ε) ∧
    (∀ p ∈ suppIn (u n) (a*R n), ∃ y ∈ Y, dist (scaled (R n) p) y < ε)

variable {a : ℕ} {R : ℕ → ℕ} {u : ℕ → Field} {Y : Set E}

theorem Limit.comp (h : Limit R u a Y) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Limit (R ∘ φ) (u ∘ φ) a Y :=
  ⟨h.compact,h.bound,fun ε hε => hφ.tendsto_atTop.eventually (h.near ε hε)⟩

theorem compact_limit (hr : ∀ n, 0 < R n)
    (hne : ∀ n, (suppIn (u n) (a*R n)).Nonempty) :
    ∃ (Y : Set E) (φ : ℕ → ℕ), StrictMono φ ∧ Limit (R ∘ φ) (u ∘ φ) a Y := by
  let K (n : ℕ) : NonemptyCompacts E :=
    ⟨⟨scaled (R n) '' (↑(suppIn (u n) (a*R n)) : Set Lattice),
       ((Finset.finite_toSet _).image _).isCompact⟩,
       (Finset.coe_nonempty.mpr (hne n)).image _⟩
  have hk (n : ℕ) : (K n : Set E) ⊆ closedBall 0 ((7/4:ℝ)*a) := by
    rintro _ ⟨p,hp,rfl⟩
    exact mem_closedBall.mpr (scaled_dist_bound (hr n) (Finset.mem_filter.mp hp).1)
  obtain ⟨Z,_,φ,hφ,hz⟩ :=
    (TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact
      (isCompact_closedBall (0:E) ((7/4:ℝ)*a))).tendsto_subseq (x := K) hk
  have hn (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      (∀ y ∈ Z, ∃ p ∈ suppIn (u (φ n)) (a*R (φ n)), dist (scaled (R (φ n)) p) y < ε) ∧
      (∀ p ∈ suppIn (u (φ n)) (a*R (φ n)), ∃ y ∈ Z, dist (scaled (R (φ n)) p) y < ε) := by
    filter_upwards [Metric.tendsto_nhds.mp hz ε hε] with n h
    rw [Metric.NonemptyCompacts.dist_eq] at h
    have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded (K (φ n)).nonempty
      Z.nonempty (K (φ n)).isCompact.isBounded Z.isCompact.isBounded
    constructor
    · intro y hy
      obtain ⟨x,⟨p,hp,rfl⟩,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hy h hf
      exact ⟨p,hp,hxy⟩
    · intro p hp
      exact exists_dist_lt_of_hausdorffDist_lt
        (show scaled (R (φ n)) p ∈ K (φ n) from ⟨p,hp,rfl⟩) h hf
  refine ⟨Z,φ,hφ,Z.isCompact,?_,hn⟩
  intro y hy i
  by_contra! he
  obtain ⟨n,h⟩ := (hn _ (sub_pos.mpr he)).exists
  obtain ⟨p,hp,hd⟩ := h.1 y hy
  have hb := (scaled_box (hr (φ n))).mp (Finset.mem_filter.mp hp).1 i
  have hh := (coord _ _ i).trans_lt hd
  rw [abs_lt] at hh
  rw [abs_le] at hb
  rcases le_total 0 (y i) with hpos|hneg
  · rw [abs_of_nonneg hpos] at hh; linarith
  · rw [abs_of_nonpos hneg] at hh; linarith

end Sparse3D.Blowup
