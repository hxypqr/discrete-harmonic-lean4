import Sparse3D.GeometricInputs

/-! From continua in a larger closed box to almost-everywhere rectifiable
sections in an inner box. Count the nontrivial components, and decompose
each constant-speed path into compact pieces using rational intervals. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
namespace Sparse3D.Slices

def window (γ : ℝ → E) (K : ℝ≥0) (q : ℚ × ℚ) : Set ℝ :=
  (Icc 0 1 ∩ Icc (q.1:ℝ) (q.2:ℝ)) ∩
  ⋂ y ∈ Icc (q.1:ℝ) (q.2:ℝ), {x | dist y x ≤ K * dist (γ y) (γ x)}

def piece {γ : ℝ → E} {C : ℝ≥0} (hc : LipschitzWith C γ) (K : ℝ≥0)
    (q : ℚ × ℚ) : Fragment where
  D := window γ K q
  f := γ
  C := max C K
  compact := (isCompact_Icc.inter_right isClosed_Icc).inter_right
    (isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (continuous_const.mul
        (continuous_const.dist hc.continuous)))
  lip := (hc.weaken (le_max_left _ _)).lipschitzOnWith
  lower := by
    intro x hx y hy
    exact (mem_iInter₂.mp hy.2 x hx.1.2).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right C K) dist_nonneg)

theorem covered_param {γ : ℝ → E} {m : ℝ} (hp : 0 < m) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (h : Tendsto (fun y => dist (γ y) (γ x) / dist y x) (𝓝[≠] x) (𝓝 (2*m))) :
    x ∈ ⋃ q, window γ (Real.toNNReal (m⁻¹)) q := by
  have h' : ∀ᶠ y in 𝓝 x, dist y x ≤ m⁻¹ * dist (γ y) (γ x) := by
    have ha := eventually_nhdsWithin_iff.mp
      (h.eventually (lt_mem_nhds (show m < 2*m by linarith)))
    filter_upwards [ha] with y hy
    by_cases hn : y = x
    · simp [hn]
    rw [inv_mul_eq_div,le_div_iff₀ hp,mul_comm]
    exact ((lt_div_iff₀ (dist_pos.mpr hn)).mp (hy hn)).le
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h'
  obtain ⟨a,ha,hax⟩ := exists_rat_btwn (show x-r < x by linarith)
  obtain ⟨b,hbx,hb⟩ := exists_rat_btwn (show x < x+r by linarith)
  refine mem_iUnion.mpr ⟨(a,b),⟨hx,hax.le,hbx.le⟩,mem_iInter₂.mpr ?_⟩
  intro y hy
  change dist y x ≤ (Real.toNNReal (m⁻¹):ℝ) * dist (γ y) (γ x)
  rw [Real.coe_toNNReal _ (by positivity)]
  apply he
  rw [mem_ball,Real.dist_eq,abs_lt]
  change (a:ℝ) ≤ y ∧ y ≤ (b:ℝ) at hy
  constructor <;> linarith [hy.1,hy.2]

theorem continuum_null (P : Parametrization) {A B : Set E} (ha : IsCompact A)
    (hc : IsConnected A) (hf : H 1 A < ⊤) {i : Fin 3} {t : ℝ}
    (hp : ∀ p ∈ A, p i = t)
    (hb : ∀ g : Fragment, (∀ x ∈ g.D, g.f x i = t) → H 1 (B ∩ g.f '' g.D) = 0) :
    H 1 (B ∩ A) = 0 := by
  by_cases hz : H 1 A = 0
  · exact measure_mono_null inter_subset_right hz
  obtain ⟨γ,C,hγ,he,hd⟩ := P A ha hc hf
  let K := Real.toNNReal (H 1 A).toReal⁻¹
  let W := ⋃ q, window γ K q
  have hW : volume (Icc 0 1 \ W) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hd)
    exact fun x hx h => hx.2 (covered_param (ENNReal.toReal_pos hz hf.ne) hx.1 (h hx.1))
  have hz' := hγ.hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num) (Icc 0 1 \ W)
  rw [hausdorffMeasure_real,hW,mul_zero] at hz'
  have hall (q : ℚ × ℚ) : H 1 (B ∩ γ '' window γ K q) = 0 := by
    apply hb (piece hγ K q)
    intro x hx
    exact hp _ (he ▸ (show γ x ∈ γ '' Icc 0 1 from ⟨x,hx.1.1,rfl⟩))
  apply measure_mono_null _ (measure_union_null (le_zero_iff.mp hz') (measure_iUnion_null hall))
  rintro x ⟨hB,hA⟩
  rw [← he] at hA
  obtain ⟨y,hy,rfl⟩ := hA
  by_cases h : y ∈ W
  · obtain ⟨q,hq⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨q,hB,y,hq,rfl⟩)
  exact Or.inl ⟨y,⟨hy,h⟩,rfl⟩

theorem length_ne_zero {A : Set E} (hc : IsConnected A) (hn : A.Nontrivial) :
    H 1 A ≠ 0 := by
  obtain ⟨x,hx,y,hy,hne⟩ := hn
  have hl := LipschitzWith.dist_left x
  have hi := hc.isPreconnected.intermediate_value hx hy hl.continuous.continuousOn
  have ht := hl.hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num) A
  have hh := (measure_mono hi).trans ht
  intro h
  rw [hausdorffMeasure_real,Real.volume_Icc,dist_self,sub_zero,
    show Measure.hausdorffMeasure 1 A = 0 from h,mul_zero] at hh
  exact (ENNReal.ofReal_pos.mpr (dist_pos.mpr hne.symm)).not_ge hh

def components (Y : Set E) :=
  {A : Set E | A.Nontrivial ∧ ∃ x ∈ Y, A = connectedComponentIn Y x}

variable {Y : Set E}
lemma component_sub (A : components Y) : A.val ⊆ Y := by
  obtain ⟨x,_,h⟩ := A.property.2
  exact h ▸ connectedComponentIn_subset Y x

lemma component_connected (A : components Y) : IsConnected A.val := by
  obtain ⟨x,hx,h⟩ := A.property.2
  rw [h]
  exact isConnected_connectedComponentIn_iff.mpr hx

lemma component_compact (hy : IsCompact Y) (A : components Y) : IsCompact A.val := by
  obtain ⟨x,hx,h⟩ := A.property.2
  haveI := isCompact_iff_compactSpace.mp hy
  rw [h,connectedComponentIn_eq_image hx]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem count_components (hy : IsCompact Y) (hf : H 1 Y < ⊤) : Countable (components Y) := by
  let f : components Y → Set E := Subtype.val
  have hd : Pairwise (Function.onFun Disjoint f) := by
    intro A B hab
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,hx,h⟩ := A.property.2
    obtain ⟨y,hy,h'⟩ := B.property.2
    change z ∈ A.val at hz
    change z ∈ B.val at hz'
    rw [h] at hz
    rw [h'] at hz'
    exact hab (Subtype.ext (h.trans ((connectedComponentIn_eq hz).trans
      ((connectedComponentIn_eq hz').symm.trans h'.symm))))
  have ht := tsum_meas_le_meas_iUnion_of_disjoint (H 1)
    (fun A => (component_compact hy A).measurableSet) hd
  have hfin := (ht.trans (measure_mono (iUnion_subset component_sub))).trans_lt hf
  have hc := (ENNReal.summable_toReal hfin.ne).countable_support
  apply Set.countable_univ_iff.mp
  refine hc.mono (fun A _ => ?_)
  exact (ENNReal.toReal_pos (length_ne_zero (component_connected A) A.property.1)
    ((measure_mono (component_sub A)).trans_lt hf).ne).ne'

/-- Section continua need only be nontrivial in the larger compact window. -/
def Continua (S Y : Set E) : Prop :=
  ∀ (i : Fin 3) (t : ℝ) (x : E), x ∈ slice i S t →
    (connectedComponentIn (slice i Y t) x).Nontrivial

theorem covered (C : Coarea) (P : Parametrization) {S : Set E}
    (hy : IsCompact Y) (hf : H 2 Y < ⊤) (hs : S ⊆ Y) (hc : Continua S Y) : Covered S := by
  intro i
  filter_upwards [finite_sections C hy.measurableSet hf i] with t ht B hB hb
  have hk : IsCompact (slice i Y t) :=
    hy.inter_right (isClosed_eq (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous continuous_const)
  haveI : Countable (components (slice i Y t)) := count_components hk ht
  have hzero (A : components (slice i Y t)) : H 1 (B ∩ A.val) = 0 :=
    continuum_null P (component_compact hk A) (component_connected A)
      ((measure_mono (component_sub A)).trans_lt ht) (fun _ hx => (component_sub A hx).2) hb
  apply measure_mono_null _ (measure_iUnion_null hzero)
  intro x hx
  have h : x ∈ slice i S t := ⟨hB hx.1,hx.2⟩
  have hx' : x ∈ slice i Y t := ⟨hs h.1,h.2⟩
  exact mem_iUnion.mpr ⟨⟨_,hc i t x h,x,hx',rfl⟩,hx.1,mem_connectedComponentIn hx'⟩

end Sparse3D.Slices
