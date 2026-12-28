import Sparse3D.NormalMotion
import Sparse3D.Octant

/-! Classification of strong tangent planes and the resulting inverse theorem. -/
noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling


theorem octant_motion {v : E} {c : ℝ} (hc : 0 < c) (hv : ∀ i, c ≤ |v i|) :
    Motion v c := by
  let s (i : Fin 3) : ℤ := if 0 ≤ v i then 1 else -1
  have hs : Signed s := by intro i; unfold s; split <;> simp
  have hv' (i : Fin 3) : c ≤ v i * s i := by
    have hi := hv i
    unfold s
    split
    · next h => simpa [abs_of_nonneg h] using hi
    · next h => simpa [abs_of_neg (lt_of_not_ge h)] using hi
  intro u R k p hr hp hk hh hn
  let g (q : Lattice) := form v (scaled R q)
  have ha (p q) : g (p+q) = g p + g q := by simp [g,scaled_add,form_add]
  have hz : g 0 = 0 := by simp [g,form,scaled_apply,External.point]
  have he (t : Signs) (i : Fin 3) : g (axis t i) = v i * t i / R := by
    fin_cases i <;> simp [g,axis,form,scaled_apply,External.point,mul_div_assoc]
  have h₁ (i : Fin 3) : c / R ≤ g (axis s i) := by
    rw [he]; exact div_le_div_of_nonneg_right (hv' i) (by positivity)
  have h₂ (i : Fin 3) : c / R ≤ -g (axis (-s) i) := by
    simpa [he,neg_div] using h₁ i
  obtain ⟨m,hlo,hhi,hm⟩ := octant (k:=k) hs hp (hh.mono (by omega)) hn
  have hbox {q} (hq : q ∈ box m) : q ∈ box (2*k) := by
    rcases q with ⟨a,b,d⟩
    simp [InBox] at hq ⊢
    omega
  have hw : c * ((k:ℝ)/R) ≤ m * (c / R) := by
    rw [← mul_div_assoc,← mul_div_assoc,mul_comm c]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hc.le)
      (by positivity)
  rcases hm with hm|hm
  · obtain ⟨q,hq,hu,hq'⟩ := roll_endpoint hs ha hz h₁ hm
    exact ⟨q,hbox hq,hu,hw.trans (hq'.trans (le_abs_self _))⟩
  · obtain ⟨q,hq,hu,hq'⟩ := roll_endpoint hs.neg (g:=fun q => -g q)
      (by simp [ha,add_comm]) (by simp [hz]) h₂ hm
    exact ⟨q,hbox hq,hu,hw.trans (hq'.trans (neg_le_abs _))⟩

open scoped InnerProductSpace
lemma normal_exists {x : E} {V : Submodule ℝ E} (hr : Module.finrank ℝ V = 2) :
    ∃ v : E, v ≠ 0 ∧ ∀ y ∈ translatedPlane x V, form v y = form v x := by
  have hn : Vᗮ ≠ ⊥ := by
    intro h
    have h' := V.finrank_add_finrank_orthogonal
    rw [h] at h'
    simp [hr,E] at h'
  obtain ⟨v,hv,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨v,h₀,?_⟩
  intro y hy
  have h := (V.mem_orthogonal v).mp hv (y-x) hy
  simp [PiLp.inner_apply,Fin.sum_univ_three] at h
  unfold form
  linarith only [h]


theorem normal_characteristic {x : E} {V : Submodule ℝ E} {v : E}
    (hn : v ≠ 0) (h : ∀ y ∈ translatedPlane x V, form v y = form v x)
    (hm : ∀ c : ℝ, 0 < c → ¬Motion v c) : Characteristic (translatedPlane x V) x := by
  have h₀ : |v 0| ≤ max |v 1| |v 2| := by
    by_contra ht
    have ht := lt_of_not_ge ht
    exact hm _ (sub_pos.mpr ht) (dominant 0 ht (by
      intro i hi; fin_cases i <;> simp at hi ⊢))
  have h₁ : |v 1| ≤ max |v 0| |v 2| := by
    by_contra ht
    have ht := lt_of_not_ge ht
    exact hm _ (sub_pos.mpr ht) (dominant 1 ht (by
      intro i hi; fin_cases i <;> simp at hi ⊢))
  have h₂ : |v 2| ≤ max |v 0| |v 1| := by
    by_contra ht
    have ht := lt_of_not_ge ht
    exact hm _ (sub_pos.mpr ht) (dominant 2 ht (by
      intro i hi; fin_cases i <;> simp at hi ⊢))
  have hz : v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0 := by
    by_contra! h'
    have hc : 0 < min |v 0| (min |v 1| |v 2|) :=
      lt_min (abs_pos.mpr h'.1) (lt_min (abs_pos.mpr h'.2.1) (abs_pos.mpr h'.2.2))
    exact hm _ hc (octant_motion hc (by
      intro i;fin_cases i <;> simp))
  unfold form at h
  have hR (z : ℝ) : max 0 |z| = |z| := max_eq_right (abs_nonneg _)
  have hL (z : ℝ) : max |z| 0 = |z| := max_eq_left (abs_nonneg _)
  rcases hz with hz|hz|hz
  · simp only [hz,abs_zero,hR] at h₁ h₂
    have he := le_antisymm h₁ h₂
    have hv : v 1 ≠ 0 := by
      intro hv
      rw [hv,abs_zero,eq_comm,abs_eq_zero] at he
      apply hn
      ext i
      fin_cases i <;> simp [hv,hz,he]
    rcases abs_eq_abs.mp he with he'|he'
    · refine ⟨.yz',?_⟩
      intro y hy
      have hy' := h y hy
      simp only [hz,← he'] at hy'
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show v 1 * (offset .yz' y - offset .yz' x) = 0 from by
        simp only [offset]; linarith only [hy'])).resolve_left hv
    · refine ⟨.yz,?_⟩
      intro y hy
      have hy' := h y hy
      simp only [hz,show v 2 = -v 1 by linarith only [he']] at hy'
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show v 1 * (offset .yz y - offset .yz x) = 0 from by
        simp only [offset]; linarith only [hy'])).resolve_left hv
  · simp only [hz,abs_zero,hR,hL] at h₀ h₂
    have he := le_antisymm h₀ h₂
    have hv : v 0 ≠ 0 := by
      intro hv
      rw [hv,abs_zero,eq_comm,abs_eq_zero] at he
      apply hn
      ext i
      fin_cases i <;> simp [hv,hz,he]
    rcases abs_eq_abs.mp he with he'|he'
    · refine ⟨.xz',?_⟩
      intro y hy
      have hy' := h y hy
      simp only [hz,← he'] at hy'
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show v 0 * (offset .xz' y - offset .xz' x) = 0 from by
        simp only [offset]; linarith only [hy'])).resolve_left hv
    · refine ⟨.xz,?_⟩
      intro y hy
      have hy' := h y hy
      simp only [hz,show v 2 = -v 0 by linarith only [he']] at hy'
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show v 0 * (offset .xz y - offset .xz x) = 0 from by
        simp only [offset]; linarith only [hy'])).resolve_left hv
  · simp only [hz,abs_zero,hL] at h₀ h₁
    have he := le_antisymm h₀ h₁
    have hv : v 0 ≠ 0 := by
      intro hv
      rw [hv,abs_zero,eq_comm,abs_eq_zero] at he
      apply hn
      ext i
      fin_cases i <;> simp [hv,hz,he]
    rcases abs_eq_abs.mp he with he'|he'
    · refine ⟨.xy',?_⟩
      intro y hy
      have hy' := h y hy
      simp only [hz,← he'] at hy'
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show v 0 * (offset .xy' y - offset .xy' x) = 0 from by
        simp only [offset]; linarith only [hy'])).resolve_left hv
    · refine ⟨.xy,?_⟩
      intro y hy
      have hy' := h y hy
      simp only [hz,show v 1 = -v 0 by linarith only [he']] at hy'
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show v 0 * (offset .xy y - offset .xy x) = 0 from by
        simp only [offset]; linarith only [hy'])).resolve_left hv

theorem characteristic_normals : NormalInput := by
  intro R u X ht hl x hx V hr htan
  obtain ⟨v,hn,h⟩ := normal_exists (x:=x) hr
  exact normal_characteristic hn h (incompatible ht hl hx htan h)

theorem uniform_order
    (G : External.Extension) (W : External.Wang) (C : Coarea)
    (P : Parametrization) (B : TangentField) (D₀ : Decomposition) (M : Approximation)
    (Q : EscapeInput) : UniformOrder :=
  uniform_of_limits G W C P B D₀ M directed_ports Q characteristic_normals

theorem local_inverse
    (G : External.Extension) (W : External.Wang) (C : Coarea)
    (P : Parametrization) (B : TangentField) (D₀ : Decomposition) (M : Approximation)
    (Q : EscapeInput) : LocalInverse :=
  inverse_of_order (uniform_order G W C P B D₀ M Q)

end Sparse3D.Blowup
