import Sparse3D.NarrowPower
import Sparse3D.Rectifiable

/-!
# A single diverging power in the blow-up

In the negation of uniform order we can choose the radius as large as we like
at each fixed order. Choose it so large that the support after the mixed
power is still subcubic. This avoids a countable nested family of limits.
-/
noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling

lemma backward {u : Field} {p : Lattice} {j : ℕ} (hp : D^[j] u p ≠ 0) :
    ∃ q ∈ box (6*j), u (p+q) ≠ 0 := by
  by_contra! h
  have hv : VanishIn (6*j) (shift p u) := fun _ _ _ hq => h _ (mem_box.mpr hq)
  have hh := power_vanish j hv
  rw [shifted_power] at hh
  apply hp
  have hz := hh 0 0 0 (by unfold InBox; omega)
  simpa only [shift, show ((0,0,0):Lattice) = 0 from rfl, add_zero] using hz

lemma propagation_count (u : Field) (r : ℤ) (j : ℕ) :
    (suppIn (D^[j] u) r).card ≤ (box (6*j)).card * (suppIn u (r + 6*j)).card := by
  let s := box (6*j)
  let t := suppIn u (r + 6*j)
  have h : suppIn (D^[j] u) r ⊆ (s ×ˢ t).image (fun z => z.2 - z.1) := by
    intro p hp
    obtain ⟨hp,hv⟩ := Finset.mem_filter.mp hp
    obtain ⟨q,hq,hu⟩ := backward hv
    exact Finset.mem_image.mpr ⟨(q,p+q),Finset.mem_product.mpr
      ⟨hq,Finset.mem_filter.mpr ⟨plus_box hp hq,hu⟩⟩,add_sub_cancel_right p q⟩
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (Finset.card_product s t).le)

lemma propagation_harmonic {r : ℤ} {u : Field} {j : ℕ}
    (h : HarmonicIn (r+6*j) u) : HarmonicIn r (D^[j] u) := by
  have aux (L : List Dir) (s : ℤ) (v : Field) (hv : HarmonicIn (s + L.length*j) v) :
      HarmonicIn s (mixed j L v) := by
    induction L generalizing v with
    | nil => simpa [mixed] using hv
    | cons e L ih =>
      apply ih
      apply harmonic_leg
      rw [List.length_cons,Nat.cast_succ,add_mul,one_mul] at hv
      exact hv.mono (by omega)
  rw [← mixed_eq]
  exact aux axes r u (by rw [axes_size];simpa)

structure Failure (A R j : ℕ) (u : Field) : Prop where
  long : 100 * (j+1) ≤ R
  wide : 100 * (j+1)^2 ≤ R
  cheap : (j+1) * A * (box (6*j)).card ≤ R
  harm : HarmonicIn (30*R-1) u
  budget : (suppIn u (30*R)).card ≤ A*R^2
  witness : ∃ p ∈ box (10*R), D^[j] u p ≠ 0

theorem failures (h : ¬UniformOrder) :
    ∃ A : ℕ, ∀ j : ℕ, ∃ (R : ℕ) (u : Field), Failure A R (j+1) u := by
  unfold UniformOrder at h
  push Not at h
  obtain ⟨A,ha⟩ := h
  refine ⟨A,fun j => ?_⟩
  obtain ⟨R,hR,u,hu,hb,hn⟩ := ha (j+1)
    (100 * (j+1+1) + 100 * (j+1+1)^2 + (j+1+1)*A*(box (6*(↑(j+1:ℕ):ℤ))).card) (by omega)
  unfold VanishIn at hn
  push Not at hn
  obtain ⟨x,y,z,hp,he⟩ := hn
  exact ⟨R,u,by constructor <;> first | omega | exact hu | exact hb |
    exact ⟨(x,y,z),mem_box.mpr hp,he⟩⟩

variable {A R j : ℕ} {u : Field}

theorem Failure.subcubic (h : Failure A R j u) :
    (j+1) * (suppIn (D^[j] u) (26*R)).card ≤ R^3 := by
  have := h.long
  have hb := (Finset.card_le_card (supp_mono u
    (show 26*(R:ℤ)+6*j ≤ 30*R by omega))).trans h.budget
  refine (Nat.mul_le_mul_left _ ((propagation_count u (26*R) j).trans
    (Nat.mul_le_mul_left _ hb))).trans ?_
  calc
    _ = ((j+1) * A * (box (6*j)).card) * R^2 := by ring
    _ ≤ R*R^2 := Nat.mul_le_mul_right _ h.cheap
    _ = R^3 := by ring

theorem Failure.harmonic (h : Failure A R j u) :
    HarmonicIn (26*R) (D^[j] u) := by
  have := h.long
  exact propagation_harmonic (h.harm.mono (by omega))

/-- The two sequences can be chosen with the same diverging scales. -/
theorem bad_sequence (h : ¬UniformOrder) :
    ∃ (A : ℕ) (R j : ℕ → ℕ) (u : ℕ → Field),
      Tendsto R atTop atTop ∧ Tendsto j atTop atTop ∧
      ∀ n, Failure A (R n) (j n) (u n) := by
  obtain ⟨A,ha⟩ := failures h
  choose R u hu using ha
  refine ⟨A,R,fun n => n+1,u,?_,tendsto_add_atTop_nat 1,hu⟩
  exact tendsto_atTop_mono (fun n => show n ≤ R n by have := (hu n).long; omega)
    tendsto_id

end Sparse3D.Blowup
