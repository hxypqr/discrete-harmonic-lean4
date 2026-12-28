import Sparse3D.CharacteristicLimit
import Sparse3D.TwoLimits

/-! A direct two-limit contradiction gives one mixed order for all
sufficiently large radii. There is no diagonal limit of all fixed orders. -/

noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling

variable {A : ℕ} {R j : ℕ → ℕ} {u : ℕ → Field} {X Y : Set E} {x : E}

theorem Pair.no_flat (h : Pair A R j u X Y) (hx : x ∈ Y) (hd : dist x 0 < 19) :
    ¬ FlatAt (window X) x := by
  rintro ⟨e,he⟩
  obtain ⟨r,hr,hr0,ht⟩ := (he.and (Ioo_mem_nhdsGT (show (0:ℝ)<1/4 by norm_num))).exists
  have hi : 0 < r/65536 := by positivity
  have hR : Tendsto (fun n => (R n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.scale
  have hj : Tendsto (fun n => (j n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.order
  have h₁ := hR.eventually (eventually_ge_atTop (4096/r))
  have h₂ := hj.eventually (eventually_ge_atTop (1024*(A:ℝ)/r^2))
  obtain ⟨n,hn,hj',hs,hX,hY⟩ := (h₁.and (h₂.and ((h.nearby
    (show 0 < r/1024 by positivity)).and
    ((h.original.near _ hi).and (h.final.near _ hi))))).exists
  rw [div_le_iff₀ hr0, mul_comm] at hn
  rw [div_le_iff₀ (by positivity : 0 < r^2)] at hj'
  let L := ⌊r*(R n:ℝ)/8⌋₊
  obtain ⟨hl,hu,hbuf,hb,hlo,hhi⟩ :=
    floor_data (R:=R n) (j:=j n) (A:=A) hr0 (by linarith) hn hs hj'
  obtain ⟨p,hp,hdp⟩ := hY.1 x hx
  have hnear : ∀ q ∈ suppIn (u n) (23*R n),
      ∃ y ∈ X, dist (scaled (R n) q) y < r/65536 := by simpa using hX.2
  have hloc := narrow_transfer hr0 ht.le (h.pos n) hlo hhi hd hr hnear hdp
  have hc := center_box (h.pos n) hd (lt_trans hdp (by linarith))
  have hz := narrow_power (M:=j n) (L:=L) (by omega) (by omega) hc
    (h.fail n).harm (h.fail n).budget hloc (by simpa using hb) (by omega)
  apply (Finset.mem_filter.mp hp).2
  have hzero := hz 0 0 0 (by unfold InBox;omega)
  simpa only [high,shift,show ((0,0,0):Lattice) = 0 from rfl,add_zero] using hzero

/-- The directed-arc and section conditions are needed only well inside
a compact limit of supports with vanishing volume density. -/
def PortInput : Prop :=
  ∀ {R : ℕ → ℕ} {u : ℕ → Field} {a : ℕ} {X : Set E},
    22 ≤ a → a ≤ 23 → Thin R u → Limit R u a X → Ports (window X) X (1/4)

def EscapeInput : Prop :=
  ∀ {R : ℕ → ℕ} {u : ℕ → Field} {a : ℕ} {X : Set E},
    22 ≤ a → a ≤ 23 → Thin R u → Limit R u a X → Escape (window X) X (1/4)

def NormalInput : Prop :=
  ∀ {R : ℕ → ℕ} {u : ℕ → Field} {X : Set E},
    Thin R u → Limit R u 23 X → ∀ x ∈ window X, ∀ V : Submodule ℝ E,
    Module.finrank ℝ V = 2 → StrongTangent (window X) x (translatedPlane x V) →
    Characteristic (translatedPlane x V) x

lemma window_measurable (hc : IsCompact X) : MeasurableSet (window X) :=
  measurableSet_ball.inter hc.measurableSet

theorem Pair.final_positive (h : Pair A R j u X Y)
    (G : External.Extension) (W : External.Wang) (C : Coarea)
    (P : PortInput) (Q : EscapeInput) :
    0 < Slices.H 2 (Metric.ball (0:E) 19 ∩ Y) := by
  have hf := (measure_mono h.subset).trans_lt (h.finite G W)
  obtain ⟨c,hc,hb⟩ := uniform_area C (P (by norm_num) (by norm_num) h.thin_last h.final)
    (Q (by norm_num) (by norm_num) h.thin_last h.final) h.final.compact hf
  obtain ⟨x,hx,hd⟩ := h.central
  have hx' : x ∈ window Y := ⟨mem_ball.mpr (by linarith),hx⟩
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity : 0 < c*(1/4)^2))
    ((hb x hx' _ (by norm_num) le_rfl).trans (measure_mono ?_))
  rintro y ⟨hy,hy'⟩
  exact ⟨mem_ball.mpr (by linarith [mem_ball.mp hy,dist_triangle y x 0]),hy'⟩

theorem Pair.original_flat (h : Pair A R j u X Y)
    (G : External.Extension) (W : External.Wang) (C : Coarea)
    (P : Parametrization) (B : TangentField) (D₀ : Decomposition) (M : Approximation)
    (P₀ : PortInput) (Q : EscapeInput) (N : NormalInput) :
    ∀ᵐ x ∂Slices.H 2, x ∈ window X → FlatAt (window X) x := by
  have hc := h.original.compact
  have hf := h.finite G W
  have hm := window_measurable hc
  have hs : window X ⊆ X := Set.inter_subset_right
  have hp := P₀ (by norm_num) (by norm_num) h.thin_zero h.original
  have hq := Q (by norm_num) (by norm_num) h.thin_zero h.original
  have hd : (0:ℝ) < 1/4 := by norm_num
  have hf' := (measure_mono hs).trans_lt hf
  have hrect := rect_of_null D₀ hm hf' (fun _ hu =>
    no_pure_part C P B hc hf hs hm (hq.continua hd hs) (cross_of_ports hp hq hd) hu)
  obtain ⟨c,hc',hl⟩ := uniform_area C hp hq hc hf
  have ho : ∀ x ∈ window X, ∃ a : ℝ, 0 < a ∧ Metric.ball x a ∩ X ⊆ window X := by
    intro x hx
    obtain ⟨a,ha,he⟩ := Metric.isOpen_iff.mp isOpen_ball _ hx.1
    exact ⟨a,ha,Set.inter_subset_inter he (fun _ h => h)⟩
  have ht := ae_strong_tangent (S:=window X) (fun _ h => h)
    (fun x hx => lower_inner (ho x hx) hd hc' hl) (M _ hm hf' hrect) hm
  filter_upwards [(ae_restrict_iff' hm).mp ht] with x hx hx'
  obtain ⟨V,hv,ht',_⟩ := hx hx'
  exact flat_of_tangent (N h.thin_zero h.original x hx' V hv ht') ht'

theorem uniform_of_limits
    (G : External.Extension) (W : External.Wang) (C : Coarea)
    (P : Parametrization) (B : TangentField) (D₀ : Decomposition) (M : Approximation)
    (P₀ : PortInput) (Q : EscapeInput) (N : NormalInput) : UniformOrder := by
  by_contra hn
  obtain ⟨A,R,j,u,X,Y,h⟩ := extract_pair hn
  have hp := h.final_positive G W C P₀ Q
  have he := h.original_flat G W C P B D₀ M P₀ Q N
  apply hp.ne'
  refine measure_mono_null ?_ (ae_iff.mp he)
  rintro x ⟨hx,hy⟩
  have hx' := mem_ball.mp hx
  exact fun hflat => h.no_flat hy hx' (hflat ⟨mem_ball.mpr (by linarith),h.subset hy⟩)


end Sparse3D.Blowup
