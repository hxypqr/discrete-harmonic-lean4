import Mathlib

/-! Coordinate slices and the obstruction from a *single* weak tangent field.
Coarea, parametrization and the weak tangent field are literature inputs.
Reverse absolute continuity and construction of the slice cover are local
to the manuscript and are kept separate. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Sparse3D.Slices

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev H (d : ℝ) := (Measure.hausdorffMeasure d : Measure E)
def slice (i : Fin 3) (S : Set E) (t : ℝ) := S ∩ {x | x i = t}
def len (i : Fin 3) (S : Set E) (t : ℝ) := H 1 (slice i S t)
def mass (i : Fin 3) (S : Set E) := ∫⁻ t, len i S t

/-- Esmayli–Hajłasz, Theorem 1.1, coordinate projections, finite Borel sets.
Allow for the normalization of Hausdorff measures. -/
def Coarea : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∀ (i : Fin 3) (S : Set E), MeasurableSet S → H 2 S < ⊤ →
    AEMeasurable (len i S) volume ∧ mass i S ≤ C * H 2 S

/-- Alberti–Ottolini, Theorem 4.4 and Remarks 3.2–3.3. The parametrization
is extended by constants at the two endpoints. -/
def Parametrization : Prop :=
  ∀ S : Set E, IsCompact S → IsConnected S → H 1 S < ⊤ →
    ∃ (γ : ℝ → E) (C : ℝ≥0), LipschitzWith C γ ∧ γ '' Icc 0 1 = S ∧
      ∀ᵐ x : ℝ, x ∈ Icc (0:ℝ) 1 → Tendsto (fun y => dist (γ y) (γ x) / dist y x)
        (𝓝[≠] x) (𝓝 (2 * (H 1 S).toReal))

def Pure (S : Set E) : Prop :=
  ∀ (D : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → E)
    (C : ℝ≥0), LipschitzOnWith C f D → H 2 (S ∩ f '' D) = 0

structure Fragment where
  D : Set ℝ
  f : ℝ → E
  C : ℝ≥0
  compact : IsCompact D
  lip : LipschitzOnWith C f D
  lower : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ C * dist (f x) (f y)

def bad (T : Set E) (τ : E → Set E) (i : Fin 3) :=
  T ∩ {p | ∃ v ∈ τ p, v i ≠ 0}

structure Weak (T : Set E) (τ : E → Set E) : Prop where
  line : ∀ p ∈ T, ∃ w : E, w ≠ 0 ∧ τ p = range fun c : ℝ => c • w
  borel : ∀ i, MeasurableSet (bad T τ i)
  along : ∀ g : Fragment, ∀ᵐ x : ℝ, x ∈ g.D → g.f x ∈ T →
    ∃ v ∈ τ (g.f x), HasDerivWithinAt g.f v g.D x

/-- Bate, Theorem 2.21(2) with Lemma 2.9 and Definition 2.7, identity
map, s = 2, d = 1. Only the three open Grassmann tests are required. -/
def TangentField : Prop :=
  ∀ S : Set E, MeasurableSet S → H 2 S < ⊤ → Pure S →
    ∃ T ⊆ S, MeasurableSet T ∧ H 2 (S \ T) = 0 ∧ ∃ τ : E → Set E, Weak T τ

theorem finite_sections (C : Coarea) {S : Set E} (h : MeasurableSet S)
    (hs : H 2 S < ⊤) (i : Fin 3) : ∀ᵐ t, len i S t < ⊤ := by
  obtain ⟨K,_,hk⟩ := C
  obtain ⟨hm,he⟩ := hk i S h hs
  exact ae_lt_top' hm (he.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hs)).ne

theorem regular (D : Set ℝ) : ∀ᵐ x : ℝ, x ∈ D → (𝓝[D \ {x}] x).NeBot := by
  have h := (countable_setOf_isolated_right_within (s := D)).measure_zero
    (μ := (volume : Measure ℝ))
  filter_upwards [ae_iff.mpr (show volume {x | ¬ ¬ (x ∈ D ∧ 𝓝[D ∩ Ioi x] x = ⊥)} = 0 by
    simpa using h)] with x hx hD
  have h' : (𝓝[D ∩ Ioi x] x).NeBot := ⟨fun e => hx ⟨hD,e⟩⟩
  exact h'.mono (nhdsWithin_mono x (fun y hy => ⟨hy.1,ne_of_gt hy.2⟩))

theorem derivative (g : Fragment) {x t : ℝ} {v : E} {i : Fin 3}
    (hf : ∀ y ∈ g.D, g.f y i = t) (hx : x ∈ g.D)
    (h : (𝓝[g.D \ {x}] x).NeBot) (hv : HasDerivWithinAt g.f v g.D x) :
    v ≠ 0 ∧ v i = 0 := by
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hv
  have he : 1 ≤ (g.C : ℝ)*‖v‖ := by
    apply ge_of_tendsto (hs.norm.const_mul (g.C : ℝ))
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ∈ g.D \ {x})
    have hn : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.2)
    rw [slope_def_module,norm_smul,norm_inv, mul_left_comm,inv_mul_eq_div]
    apply (le_div_iff₀ hn).mpr
    rw [one_mul,← dist_eq_norm,← dist_eq_norm]
    exact g.lower y hy.1 x hx
  refine ⟨fun e => by norm_num [e] at he,?_⟩
  apply tendsto_nhds_unique_of_eventuallyEq
    (((EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.tendsto v).comp hs) tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with y (hy : y ∈ g.D \ {x})
  change slope g.f x y i = 0
  simp [slope_def_module,hf x hx,hf y hy.1]

variable {T : Set E} {τ : E → Set E}

theorem fragment_null (w : Weak T τ) (g : Fragment) {t : ℝ} {i : Fin 3}
    (hf : ∀ y ∈ g.D, g.f y i = t) : H 1 (bad T τ i ∩ g.f '' g.D) = 0 := by
  let A := g.D ∩ g.f ⁻¹' bad T τ i
  have ha : volume A = 0 := by
    have he : ∀ᵐ x : ℝ, x ∉ A := by
      filter_upwards [regular g.D,w.along g] with x hx hw h
      obtain ⟨v,hv,hd⟩ := hw h.1 h.2.1
      obtain ⟨hn,hz⟩ := derivative g hf h.1 (hx h.1) hd
      obtain ⟨u,hu,he⟩ := h.2.2
      obtain ⟨a,_,ha⟩ := w.line _ h.2.1
      rw [ha] at hu hv
      obtain ⟨c,rfl⟩ := hu
      obtain ⟨b,rfl⟩ := hv
      have hb : b ≠ 0 := fun e => hn (by simp [e])
      have hi : a i = 0 := (mul_eq_zero.mp (show b*a i = 0 from hz)).resolve_left hb
      exact he (by simp [hi])
    simpa using ae_iff.mp he
  have hl : LipschitzOnWith g.C g.f A := g.lip.mono inter_subset_left
  have hh := hl.hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num)
  rw [hausdorffMeasure_real,ha,mul_zero] at hh
  apply le_zero_iff.mp
  refine (measure_mono ?_).trans hh
  rintro y ⟨hy,x,hx,rfl⟩
  exact ⟨x,⟨hx,hy⟩,rfl⟩

/-- Two local obligations proved in Continua and Reverse. In particular, neither of these
is part of the statement taken from Bate. -/
def Covered (S : Set E) : Prop :=
  ∀ i : Fin 3, ∀ᵐ t : ℝ, ∀ B ⊆ S, (∀ g : Fragment, (∀ x ∈ g.D, g.f x i = t) →
    H 1 (B ∩ g.f '' g.D) = 0) → len i B t = 0

def Reverse (S : Set E) : Prop :=
  ∀ (i : Fin 3) (B : Set E), B ⊆ S → MeasurableSet B → mass i B = 0 → H 2 B = 0

theorem bad_null (C : Coarea) {S : Set E} (_hm : MeasurableSet S) (hs : H 2 S < ⊤)
    (hc : Covered S) (hr : Reverse S) (ht : T ⊆ S) (w : Weak T τ) (i : Fin 3) :
    H 2 (bad T τ i) = 0 := by
  have hb : bad T τ i ⊆ S := inter_subset_left.trans ht
  apply hr i _ hb (w.borel i)
  obtain ⟨_,_,h⟩ := C
  apply (lintegral_eq_zero_iff' (h i _ (w.borel i) ((measure_mono hb).trans_lt hs)).1).mpr
  filter_upwards [hc i] with t hcov
  exact hcov _ hb (fun g => fragment_null w g)

theorem pure_null (C : Coarea) (B : TangentField) {S : Set E} (hm : MeasurableSet S)
    (hs : H 2 S < ⊤) (hc : Covered S) (hr : Reverse S)
    {U : Set E} (hu : U ⊆ S) (hm' : MeasurableSet U) (hp : Pure U) : H 2 U = 0 := by
  obtain ⟨T,ht,_,hz,τ,w⟩ := B U hm' ((measure_mono hu).trans_lt hs) hp
  have he := measure_iUnion_null (bad_null C hm hs hc hr (ht.trans hu) w)
  apply measure_mono_null _ (measure_union_null hz he)
  intro x hx
  by_cases hx' : x ∈ T
  · obtain ⟨a,ha,he'⟩ := w.line x hx'
    have hne : ∃ i : Fin 3, a i ≠ 0 := by
      by_contra! e
      exact ha (by ext i; exact e i)
    obtain ⟨i,hi⟩ := hne
    exact Or.inr (mem_iUnion.mpr ⟨i,hx',a,by rw [he']; exact ⟨1,one_smul ℝ a⟩,hi⟩)
  exact Or.inl ⟨hx,hx'⟩

end Sparse3D.Slices
