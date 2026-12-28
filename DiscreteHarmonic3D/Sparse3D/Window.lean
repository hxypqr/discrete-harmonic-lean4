import Sparse3D.StrongTangent
import Sparse3D.FiniteArea

/-! Local inputs on the support limit. A short directed arc passes through
every intermediate coordinate. A connected subset of the section then
runs out to the boundary of a larger window. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace Sparse3D.Slices

variable {S Y : Set E} {δ : ℝ}

/-- Two directed arcs may be united at their common base point. -/
def Ports (S Y : Set E) (δ : ℝ) : Prop :=
  ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ δ → ∀ i : Fin 3,
    ∃ A ⊆ Y, IsPreconnected A ∧ (∀ p ∈ A, dist p x ≤ 2*r) ∧
      ∃ a ∈ A, ∃ b ∈ A, a i ≤ x i - r ∧ x i + r ≤ b i

def Escape (S Y : Set E) (δ : ℝ) : Prop :=
  ∀ x ∈ S, ∀ p ∈ Y, dist p x ≤ δ → ∀ i : Fin 3, ∃ A ⊆ slice i Y (p i),
    IsPreconnected A ∧ p ∈ A ∧ ∃ b ∈ A, δ ≤ dist b p

theorem Escape.continua (h : Escape S Y δ) (hd : 0 < δ) (hs : S ⊆ Y) :
    Continua S Y := by
  intro i t x hx
  obtain ⟨A,ha,hc,hx',b,hb,hb'⟩ := h x hx.1 x (hs hx.1)
    (by simpa using hd.le) i
  rw [show x i = t from hx.2] at ha
  have he := hc.subset_connectedComponentIn hx' ha
  exact ⟨x,he hx',b,he hb,(dist_pos.mp (hd.trans_le hb')).symm⟩

theorem crossing (P : Ports S Y δ) (Q : Escape S Y δ)
    {x : E} (hx : x ∈ S) {r : ℝ} (hr : 0 < r) (hr' : r ≤ δ)
    (i : Fin 3) (t : ℝ) (ht : t ∈ Icc (x i - r/8) (x i + r/8)) :
    ∃ A ⊆ slice i Y t, IsPreconnected A ∧
      ∃ a ∈ A, ∃ b ∈ A, dist a x ≤ r/4 ∧ 3*r/4 ≤ dist b x := by
  obtain ⟨A,hA,hc,hd,a,ha,b,hb,he,he'⟩ := P x hx (r/8) (by positivity) (by linarith) i
  have hv := hc.intermediate_value ha hb
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.continuousOn
  obtain ⟨p,hp,h⟩ := hv ⟨he.trans ht.1,ht.2.trans he'⟩
  have hp' := hd p hp
  obtain ⟨B,hB,hc',hm,q,hq,hq'⟩ := Q x hx p (hA hp) (by linarith) i
  rw [show p i = t from h] at hB
  exact ⟨B,hB,hc',p,hm,q,hq,by linarith,by linarith [dist_triangle_right q p x]⟩

theorem cross_of_ports (P : Ports S Y δ) (Q : Escape S Y δ) (hd : 0 < δ) :
    Cross S Y := by
  intro x hx
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr
  exact crossing P Q hx hr.1 hr.2.le

theorem slice_bound (P : Ports S Y δ) (Q : Escape S Y δ)
    {x : E} (hx : x ∈ S) {r : ℝ} (hr : 0 < r) (hr' : r ≤ δ) (i : Fin 3) :
    ENNReal.ofReal (r^2/8) ≤ mass i (Metric.ball x r ∩ Y) := by
  let J := Icc (x i - r/8) (x i + r/8)
  have hl : J.indicator (fun _ => ENNReal.ofReal (r/2)) ≤ len i (Metric.ball x r ∩ Y) := by
    intro t
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht]
      obtain ⟨A,ha,ha',a,h₁,b,h₂,hd,hd'⟩ := crossing P Q hx hr hr' i t ht
      exact cross_len hr ha ha' h₁ h₂ hd hd'
    · rw [indicator_of_notMem ht]
      exact zero_le
  refine le_trans ?_ (lintegral_mono hl)
  rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by congr 1; ring)

theorem uniform_area (C : Coarea) (P : Ports S Y δ) (Q : Escape S Y δ)
    (hy : IsCompact Y) (hf : H 2 Y < ⊤) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ δ →
      ENNReal.ofReal (c*r^2) ≤ H 2 (Metric.ball x r ∩ Y) := by
  obtain ⟨K,hK,h⟩ := C
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨1/(8*(K:ℝ)),by positivity,?_⟩
  intro x hx r hr hr'
  have hu := (slice_bound P Q hx hr hr' 0).trans
    (h 0 _ (measurableSet_ball.inter hy.measurableSet)
      ((measure_mono inter_subset_right).trans_lt hf)).2
  have he : 1/(8*(K:ℝ))*r^2 = (r^2/8)/(K:ℝ) := by field_simp
  rw [he,ENNReal.ofReal_div_of_pos hk,ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.div_le_iff (by positivity) (by simp)).mpr (by rwa [mul_comm])

theorem inner_null (G : External.Extension) (W : External.Wang) (C : Coarea)
    (P : Parametrization) (Bate : TangentField)
    (hy : IsCompact Y) {A : ℝ} (ha : 0 ≤ A) (hlim : FiniteArea.InnerLimit Y A)
    (hs : S ⊆ Y) (hm : MeasurableSet S) (hd : 0 < δ)
    (hp : Ports S Y δ) (he : Escape S Y δ)
    {U : Set E} (hu : U ⊆ S) (hm' : MeasurableSet U) (hpu : Pure U) : H 2 U = 0 :=
  no_pure_part C P Bate hy (hlim.finite G W hy ha) hs hm
    (he.continua hd hs) (cross_of_ports hp he hd) hu hm' hpu


theorem inner_strong (G : External.Extension) (W : External.Wang) (C : Coarea)
    (hy : IsCompact Y) {A : ℝ} (ha : 0 ≤ A) (hlim : FiniteArea.InnerLimit Y A)
    (hd : 0 < δ) (hp : Ports S Y δ) (he : Escape S Y δ)
    {x : E} {P : Set E} (ht : ApproxTangent Y x P) : StrongTangent S x P := by
  obtain ⟨c,hc,h⟩ := uniform_area C hp he hy (hlim.finite G W hy ha)
  refine strong_tangent ⟨c,hc,?_⟩ ht
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr y hy' t ht' ht''
  exact h y hy'.2 t ht' (ht''.trans hr.2.le)

end Sparse3D.Slices
