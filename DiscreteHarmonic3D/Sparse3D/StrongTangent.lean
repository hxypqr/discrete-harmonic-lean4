import Sparse3D.Reverse

/-! The tangent upgrade in Proposition inv:strong. No density theorem
is assumed by the upgrade. The area lower bound must be uniform for
nearby centers, including those in the exceptional set for tangency. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace Sparse3D.Slices

/-- Nearby centers lie in S, while the measured set may be a larger
compact piece Y on which one has the approximate tangent estimate. -/
def LowerArea (S Y : Set E) (x : E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y ∈ Metric.ball x r ∩ S,
    ∀ t : ℝ, 0 < t → t ≤ r → ENNReal.ofReal (c*t^2) ≤ H 2 (Metric.ball y t ∩ Y)

/-- Outside the cone around P with vertex x and aperture a.
We only need the strict inequality, so boundary conventions are harmless. -/
def outsideCone (Y : Set E) (x : E) (P : Set E) (a r : ℝ) :=
  (Metric.ball x r ∩ Y) ∩ {z | a * dist z x < Metric.infDist z P}

/-- The vanishing excess part of the approximate tangent condition.
The application takes P to be the affine plane through x. -/
def ApproxTangent (Y : Set E) (x : E) (P : Set E) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 →
    Tendsto (fun r => H 2 (outsideCone Y x P a r) / ENNReal.ofReal (r^2))
      (𝓝[>] (0:ℝ)) (𝓝 0)

def innerCube (x : E) (r : ℝ) := {z : E | ∀ i, |z i - x i| ≤ r}

/-- The uniform ε formulation on the closed coordinate cubes of the
paper, with no exceptional set of points y. -/
def StrongTangent (S : Set E) (x : E) (P : Set E) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y ∈ innerCube x r ∩ S,
    Metric.infDist y P < η*r

variable {S Y P : Set E} {x y : E} {r a η : ℝ}

lemma innerCube_ball (hr : 0 < r) (hy : y ∈ innerCube x r) :
    dist y x < 2*r := by
  rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*r),
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  have he (i : Fin 3) : ((y-x) i)^2 ≤ r^2 := by
    rw [PiLp.sub_apply,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
  nlinarith [he 0,he 1,he 2]

/-- A single distant point creates an entire ball of excess. -/
lemma outside_ball (hr : 0 < r) (ha : 0 < a) (ha' : a < 1) (he : 4*a ≤ η)
    (hy : y ∈ innerCube x r) (hd : η*r ≤ Metric.infDist y P) :
    Metric.ball y (a*r) ∩ Y ⊆ outsideCone Y x P a (3*r) := by
  rintro z ⟨hz,hY⟩
  rw [mem_ball] at hz
  have hx : dist z x < 3*r := by
    linarith only [dist_triangle z y x,hz,innerCube_ball hr hy,
      mul_lt_mul_of_pos_right ha' hr]
  refine ⟨⟨mem_ball.mpr hx,hY⟩,?_⟩
  change a * dist z x < Metric.infDist z P
  have hu : Metric.infDist y P ≤ Metric.infDist z P + dist y z :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm y z] at hu
  linarith only [hu,hd,hz,mul_le_mul_of_nonneg_right he hr.le,
    mul_lt_mul_of_pos_left hx ha]

lemma dilate_three :
    Tendsto (fun r : ℝ => 3*r) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h.const_mul 3
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact mul_pos (by norm_num) hr

/-- A fixed aperture and an arbitrary prescribed positive coefficient. -/
theorem ApproxTangent.excess (ht : ApproxTangent Y x P) (ha : 0 < a) (ha' : a < 1)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), H 2 (outsideCone Y x P a r) < ENNReal.ofReal (b*r^2) := by
  filter_upwards [self_mem_nhdsWithin,
    (ht a ha ha').eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hb))]
    with r (hr : 0 < r) he
  rw [ENNReal.ofReal_mul hb.le]
  exact (ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mp he

theorem strong_tangent (h : LowerArea S Y x) (ht : ApproxTangent Y x P) :
    StrongTangent S x P := by
  obtain ⟨c,hc,hl⟩ := h
  intro η hη
  let a := min (η/8) (1/2)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha' : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hη' : 4*a ≤ η := by
    have he : a ≤ η/8 := min_le_left _ _
    linarith
  have hb := ht.excess ha ha' (by positivity : 0 < c*a^2/9)
  filter_upwards [self_mem_nhdsWithin,dilate_three.eventually hl,
    dilate_three.eventually hb] with r (hr : 0 < r) hlow hup
  rintro y ⟨hy,hS⟩
  by_contra! hd
  have hy' : y ∈ Metric.ball x (3*r) ∩ S :=
    ⟨mem_ball.mpr (by linarith [innerCube_ball hr hy]),hS⟩
  have hm := (hlow y hy' (a*r) (mul_pos ha hr)
    (by linarith [mul_lt_mul_of_pos_right ha' hr])).trans
    (measure_mono (outside_ball (Y:=Y) hr ha ha' hη' hy hd))
  rw [show c * (a*r)^2 = c*a^2/9 * (3*r)^2 by ring] at hm
  exact hup.not_ge hm

/-- The supremum in equation (inv:strong-def). -/
def maxDeviation (S : Set E) (x : E) (P : Set E) (r : ℝ) :=
  sSup ((fun y => Metric.infDist y P) '' (innerCube x r ∩ S))

theorem StrongTangent.littleO (hs : StrongTangent S x P) :
    Asymptotics.IsLittleO (𝓝[>] (0:ℝ)) (maxDeviation S x P) (fun r : ℝ => r) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro η hη
  filter_upwards [self_mem_nhdsWithin,hs η hη] with r (hr : 0 < r) he
  have hn : 0 ≤ maxDeviation S x P r := by
    apply Real.sSup_nonneg
    rintro _ ⟨y,_,rfl⟩
    exact Metric.infDist_nonneg
  rw [Real.norm_of_nonneg hn,Real.norm_of_nonneg hr.le]
  apply Real.sSup_le _ (mul_nonneg hη.le hr.le)
  rintro _ ⟨y,hy,rfl⟩
  exact (he y hy).le

theorem strong_littleO (h : LowerArea S Y x) (ht : ApproxTangent Y x P) :
    Asymptotics.IsLittleO (𝓝[>] (0:ℝ)) (maxDeviation S x P) (fun r : ℝ => r) :=
  (strong_tangent h ht).littleO

def translatedPlane (x : E) (V : Submodule ℝ E) : Set E :=
  {y | y-x ∈ V}

/-- If approximate tangent planes exist almost everywhere on the
larger piece, they give strong tangent planes almost everywhere on
the smaller one. No measurable choice of V is required. -/
theorem ae_strong_tangent (hs : S ⊆ Y) (hl : ∀ x ∈ S, LowerArea S Y x)
    (ht : ∀ᵐ x ∂(H 2).restrict Y, ∃ V : Submodule ℝ E,
      Module.finrank ℝ V = 2 ∧ ApproxTangent Y x (translatedPlane x V))
    (hm : MeasurableSet S) :
    ∀ᵐ x ∂(H 2).restrict S, ∃ V : Submodule ℝ E, Module.finrank ℝ V = 2 ∧
      StrongTangent S x (translatedPlane x V) ∧
      Asymptotics.IsLittleO (𝓝[>] (0:ℝ))
        (maxDeviation S x (translatedPlane x V)) (fun r : ℝ => r) := by
  have hle : (H 2).restrict S ≤ (H 2).restrict Y := Measure.restrict_mono hs le_rfl
  filter_upwards [ae_restrict_mem hm,ht.filter_mono (ae_mono hle)] with x hx he
  obtain ⟨V,hV,ht'⟩ := he
  have hstrong := strong_tangent (hl x hx) ht'
  exact ⟨V,hV,hstrong,hstrong.littleO⟩

end Sparse3D.Slices
