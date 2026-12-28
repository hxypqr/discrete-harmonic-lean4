import Sparse3D.Continua

/-! The reverse absolute continuity argument in the rectifiability proof.
All coverings are Euclidean balls. The fixed loss in passing to balls has
no effect on the null-set conclusion. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace Sparse3D.Slices
variable {Y S B : Set E}

theorem sliced_measure (C : Coarea) (hy : MeasurableSet Y) (hf : H 2 Y < ⊤)
    (i : Fin 3) : ∃ μ : Measure E, IsFiniteMeasure μ ∧
      ∀ A : Set E, MeasurableSet A → μ A = mass i (A ∩ Y) := by
  obtain ⟨K,_,hK⟩ := C
  let m := fun (A : Set E) (_ : MeasurableSet A) => mass i (A ∩ Y)
  have h0 : m ∅ MeasurableSet.empty = 0 := by simp [m,mass,len,slice]
  have hu : ∀ ⦃f : ℕ → Set E⦄ (h : ∀ j, MeasurableSet (f j)),
      Pairwise (Function.onFun Disjoint f) →
      m (⋃ j, f j) (MeasurableSet.iUnion h) = ∑' j, m (f j) (h j) := by
    intro f h hd
    have ha (j) := (hK i (f j ∩ Y) ((h j).inter hy)
      ((measure_mono inter_subset_right).trans_lt hf)).1
    have he (t : ℝ) : len i ((⋃ j, f j) ∩ Y) t = ∑' j, len i (f j ∩ Y) t := by
      simp only [len,slice,iUnion_inter]
      apply measure_iUnion
      · intro j k hne
        exact (hd hne).mono (inter_subset_left.trans inter_subset_left)
          (inter_subset_left.trans inter_subset_left)
      · exact fun j => ((h j).inter hy).inter
          (isClosed_eq (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous continuous_const).measurableSet
    simp only [m,mass,he]
    exact lintegral_tsum ha
  refine ⟨Measure.ofMeasurable m h0 hu,⟨?_⟩,fun A h => Measure.ofMeasurable_apply A h⟩
  rw [Measure.ofMeasurable_apply _ MeasurableSet.univ]
  simp only [m,univ_inter]
  exact (hK i Y hy hf).2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)

def DenseAt (μ : Measure E) (x : E) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ENNReal.ofReal (r^2/8) ≤ μ (ball x r)

lemma diam_bound (x : E) {r : ℝ} (_hr : 0 < r) :
    ediam (ball x (5*r)) ≤ ENNReal.ofReal (10*r) := by
  apply Metric.ediam_le
  intro y hy z hz
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [mem_ball] at hy hz
  linarith [dist_triangle_right y z x]

theorem small_cover (μ : Measure E) {O : Set E} (ho : IsOpen O) (hs : B ⊆ O)
    (h : ∀ x ∈ B, DenseAt μ x) {ε : ℝ} (he : 0 < ε) :
    ∃ (T : Set E) (_ : Countable T) (U : T → Set E),
      B ⊆ ⋃ j, U j ∧ (∀ j, ediam (U j) ≤ ENNReal.ofReal (10*ε)) ∧
      (∑' j, ediam (U j) ^ (2:ℝ)) ≤ ENNReal.ofReal 800 * μ O := by
  have h' (x : E) (hx : x ∈ B) : ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ ball x r ⊆ O ∧
      ENNReal.ofReal (r^2/8) ≤ μ (ball x r) := by
    obtain ⟨δ,hδ,hs'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hs hx))
    have H : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < ε ∧ r < δ ∧
        ENNReal.ofReal (r^2/8) ≤ μ (ball x r) := by
      filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT he,
        Ioo_mem_nhdsGT hδ,h x hx] with r hr hr' hr'' hd
      exact ⟨hr,hr'.2,hr''.2,hd⟩
    obtain ⟨r,hr,hε,hδ',hd⟩ := H.exists
    exact ⟨r,hr,hε.le,(ball_subset_ball hδ'.le).trans hs',hd⟩
  choose! r hp hr hu hm using h'
  obtain ⟨T,hT,hd,hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    B id r ε hr 5 (by norm_num)
  haveI : Countable T := countable_coe_iff.mpr
    (hd.countable_of_nonempty_interior fun x hx => by
      rw [isOpen_ball.interior_eq]
      exact ⟨x,mem_ball_self (hp x (hT hx))⟩)
  refine ⟨T,inferInstance,fun j => ball j.val (5*r j),?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hs'⟩ := hc x hx
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hs' (mem_ball_self (hp x hx))⟩
  · exact fun j => (diam_bound j.val (hp j.val (hT j.property))).trans
      (ENNReal.ofReal_le_ofReal (by gcongr; exact hr j.val (hT j.property)))
  · have hd' : Pairwise (Function.onFun Disjoint (fun j : T => ball j.val (r j.val))) :=
      fun a b hab => hd a.property b.property (fun e => hab (Subtype.ext e))
    have hsum := tsum_meas_le_meas_iUnion_of_disjoint μ
      (fun j : T => (isOpen_ball (x := j.val) (ε := r j.val)).measurableSet) hd'
    refine le_trans ?_ (mul_le_mul_right (hsum.trans
      (measure_mono (iUnion_subset fun j : T => hu _ (hT j.property)))) _)
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro j
    have hr' := hp j.val (hT j.property)
    rw [ENNReal.rpow_two]
    refine (pow_le_pow_left₀ (by simp) (diam_bound _ hr') 2).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity),show (10*r j.val)^2 =
      800*(r j.val^2/8) by ring,ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul_right (hm _ (hT j.property)) _

theorem absolute (μ : Measure E) [IsFiniteMeasure μ] (h : ∀ x ∈ B, DenseAt μ x)
    (hz : μ B = 0) : H 2 B = 0 := by
  obtain ⟨ε,_,hp,he⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have ho (n : ℕ) := B.exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal (ε n))
    (hz ▸ ENNReal.ofReal_pos.mpr (hp n))
  choose O hs hO hm using ho
  choose T hi U hu hd hb using fun n => small_cover μ (hO n) (hs n) h (hp n)
  letI : ∀ n, Countable (T n) := hi
  have ht : Tendsto (fun n => ENNReal.ofReal (10*ε n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (he.const_mul 10)
  apply le_zero_iff.mp
  refine (Measure.hausdorffMeasure_le_liminf_tsum 2 B _ ht U
    (Eventually.of_forall hd) (Eventually.of_forall hu)).trans ?_
  refine liminf_le_of_le (h := ?_)
  intro b hle
  have ht' : Tendsto (fun n => ENNReal.ofReal 800 * ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa only [mul_zero,ENNReal.ofReal_zero,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 800)]
      using ENNReal.tendsto_ofReal (he.const_mul 800)
  apply ge_of_tendsto ht'
  filter_upwards [hle] with n hn
  exact hn.trans ((hb n).trans (mul_le_mul_right (hm n).le _))

/-- A continuum crossing a short annulus supplies the slice lower bound.
For a ball of radius r use a height interval of length r/4. -/
def Cross (S Y : Set E) : Prop :=
  ∀ (x : E), x ∈ S → ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i : Fin 3,
    ∀ t ∈ Icc (x i - r/8) (x i + r/8), ∃ A ⊆ slice i Y t, IsPreconnected A ∧
      ∃ a ∈ A, ∃ b ∈ A, dist a x ≤ r/4 ∧ 3*r/4 ≤ dist b x

lemma cross_len {x : E} {r : ℝ} (hr : 0 < r) {i : Fin 3} {t : ℝ}
    {A : Set E} (ha : A ⊆ slice i Y t) (hc : IsPreconnected A)
    {a b : E} (h₁ : a ∈ A) (h₂ : b ∈ A) (hd : dist a x ≤ r/4) (hd' : 3*r/4 ≤ dist b x) :
    ENNReal.ofReal (r/2) ≤ len i (ball x r ∩ Y) t := by
  let f := fun z : E => dist z x
  have hl := LipschitzWith.dist_left x
  have he := hc.intermediate_value h₁ h₂ hl.continuous.continuousOn
  have hh : Icc (r/4) (3*r/4) ⊆ f '' slice i (ball x r ∩ Y) t := by
    intro s hs
    obtain ⟨z,hz,h⟩ := he ⟨hd.trans hs.1,hs.2.trans hd'⟩
    change dist z x = s at h
    exact ⟨z,⟨⟨mem_ball.mpr (by linarith [hs.2]),(ha hz).1⟩,(ha hz).2⟩,h⟩
  have ht := (measure_mono hh).trans
    (hl.hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num) _)
  rw [hausdorffMeasure_real,Real.volume_Icc,show 3*r/4-r/4 = r/2 by ring] at ht
  simpa [len,H] using ht

theorem reverse_slices (C : Coarea) (hy : MeasurableSet Y) (hf : H 2 Y < ⊤)
    (hs : S ⊆ Y) (hc : Cross S Y) : Reverse S := by
  intro i B hB hm hz
  obtain ⟨μ,hμ,h⟩ := sliced_measure C hy hf i
  have hz' : μ B = 0 := by rw [h B hm,inter_eq_left.mpr (hB.trans hs),hz]
  refine absolute μ ?_ hz'
  intro x hx
  filter_upwards [self_mem_nhdsWithin,hc x (hB hx)] with r (hr : 0 < r) he
  rw [h _ measurableSet_ball]
  let J := Icc (x i - r/8) (x i + r/8)
  have hl : J.indicator (fun _ => ENNReal.ofReal (r/2)) ≤ len i (ball x r ∩ Y) := by
    intro t
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht]
      obtain ⟨A,ha,ha',a,h₁,b,h₂,hd,hd'⟩ := he i t ht
      exact cross_len hr ha ha' h₁ h₂ hd hd'
    · rw [indicator_of_notMem ht]
      exact zero_le
  refine le_trans ?_ (lintegral_mono hl)
  rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by congr 1; ring)

theorem no_pure_part (C : Coarea) (P : Parametrization) (Bate : TangentField)
    (hy : IsCompact Y) (hf : H 2 Y < ⊤) (hs : S ⊆ Y) (hm : MeasurableSet S)
    (hl : Continua S Y) (hc : Cross S Y)
    {U : Set E} (hu : U ⊆ S) (hm' : MeasurableSet U) (hp : Pure U) : H 2 U = 0 :=
  pure_null C Bate hm ((measure_mono hs).trans_lt hf)
    (covered C P hy hf hs hl) (reverse_slices C hy.measurableSet hf hs hc) hu hm' hp

end Sparse3D.Slices
