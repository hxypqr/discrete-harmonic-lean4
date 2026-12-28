import Sparse3D.Window

/-! The two general Euclidean rectifiability results used at the end
of the proof, with the local geometry and null-set arguments separated. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Sparse3D.Slices

abbrev E₂ := EuclideanSpace ℝ (Fin 2)

def Rectifiable (S : Set E) : Prop :=
  ∃ f : ℕ → E₂ → E, (∀ n, ∃ C : ℝ≥0, LipschitzWith C (f n)) ∧
    H 2 (S \ ⋃ n, range (f n)) = 0

/-- Mattila, Geometry of Sets and Measures in Euclidean Spaces,
Theorem 15.6. The Borel container need not be a subset of the input. -/
def Decomposition : Prop :=
  ∀ S : Set E, H 2 S < ⊤ → ∃ B : Set E, MeasurableSet B ∧ Rectifiable B ∧ Pure (S \ B)

/-- Mattila, Theorem 15.19, (1) implies (4). Only conical excess is used. -/
def Approximation : Prop :=
  ∀ S : Set E, MeasurableSet S → H 2 S < ⊤ → Rectifiable S →
    ∀ᵐ x ∂(H 2).restrict S, ∃ V : Submodule ℝ E,
      Module.finrank ℝ V = 2 ∧ ApproxTangent S x (translatedPlane x V)

theorem rect_of_null (D : Decomposition) {S : Set E} (hm : MeasurableSet S)
    (hf : H 2 S < ⊤) (h : ∀ U ⊆ S, MeasurableSet U → Pure U → H 2 U = 0) :
    Rectifiable S := by
  obtain ⟨B,hB,⟨f,hl,he⟩,hp⟩ := D S hf
  refine ⟨f,hl,measure_mono_null ?_ (measure_union_null
    (h _ sdiff_subset (hm.diff hB) hp) he)⟩
  rintro x ⟨hx,hn⟩
  by_cases hb : x ∈ B
  · exact Or.inr ⟨hb,hn⟩
  exact Or.inl ⟨hx,hb⟩

/-- In a relatively open inner window the ball lower bound also holds
for the inner measure, uniformly for centers within one small radius. -/
theorem lower_inner {S Y : Set E} {x : E} (ho : ∃ a : ℝ, 0 < a ∧ Metric.ball x a ∩ Y ⊆ S)
    {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c)
    (h : ∀ y ∈ S, ∀ r : ℝ, 0 < r → r ≤ δ →
      ENNReal.ofReal (c*r^2) ≤ H 2 (Metric.ball y r ∩ Y)) : LowerArea S S x := by
  obtain ⟨a,ha,he⟩ := ho
  refine ⟨c,hc,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hd,Ioo_mem_nhdsGT (half_pos ha)] with r hr hr' y hy t ht ht'
  refine (h y hy.2 t ht (ht'.trans hr.2.le)).trans (measure_mono ?_)
  rintro z ⟨hz,hz'⟩
  refine ⟨hz,he ⟨Metric.mem_ball.mpr ?_,hz'⟩⟩
  linarith [Metric.mem_ball.mp hz,Metric.mem_ball.mp hy.1,hr'.2,dist_triangle z y x]

/-- The limit-set conclusion, conditional on the two geometric constructions.
The compact outer window provides space for the section continua. -/
theorem limit_geometry (G : External.Extension) (W : External.Wang) (C : Coarea)
    (P : Parametrization) (Bate : TangentField) (D : Decomposition) (M : Approximation)
    {S Y : Set E} (hy : IsCompact Y) {A : ℝ} (ha : 0 ≤ A) (hlim : FiniteArea.InnerLimit Y A)
    (hs : S ⊆ Y) (hm : MeasurableSet S)
    (ho : ∀ x ∈ S, ∃ a : ℝ, 0 < a ∧ Metric.ball x a ∩ Y ⊆ S) {δ : ℝ} (hd : 0 < δ)
    (hp : Ports S Y δ) (he : Escape S Y δ) :
    H 2 Y < ⊤ ∧ Rectifiable S ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ δ →
      ENNReal.ofReal (c*r^2) ≤ H 2 (Metric.ball x r ∩ Y)) ∧
    ∀ᵐ x ∂(H 2).restrict S, ∃ V : Submodule ℝ E, Module.finrank ℝ V = 2 ∧
      StrongTangent S x (translatedPlane x V) ∧
      Asymptotics.IsLittleO (𝓝[>] (0:ℝ))
        (maxDeviation S x (translatedPlane x V)) (fun r : ℝ => r) := by
  have hf := hlim.finite G W hy ha
  have hf' := (measure_mono hs).trans_lt hf
  have hr := rect_of_null D hm hf' (fun _ hu =>
    inner_null G W C P Bate hy ha hlim hs hm hd hp he hu)
  have h := uniform_area C hp he hy hf
  refine ⟨hf,hr,h,?_⟩
  obtain ⟨c,hc,hl⟩ := h
  exact ae_strong_tangent Subset.rfl (fun x hx => lower_inner (ho x hx) hd hc hl)
    (M S hm hf' hr) hm

end Sparse3D.Slices
