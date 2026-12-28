import Sparse3D.LatticeInputs
import Sparse3D.GeometricInputs

/-! Finite area of the scaled support limit. The net is chosen in the
finite lattice support. This avoids choosing a separated subset of the
limiting set or requiring any measurability of that set. -/
noncomputable section
open MeasureTheory Filter Topology Metric
open scoped ENNReal
namespace Sparse3D.FiniteArea
open Slices External

/-- Rescaling into Euclidean three-space. -/
def scaled (R : ℕ) (p : Lattice) : E :=
  (R:ℝ)⁻¹ • (WithLp.toLp 2 (point p) : E)

def Separated (L : ℕ) (T : Finset Lattice) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, p ≠ q → q-p ∉ box (2*L)

lemma reverse_box {p q : Lattice} {L : ℕ} (h : q-p ∈ box (2*L)) :
    p-q ∈ box (2*L) := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨x,y,z⟩
  simp only [Prod.mk_sub_mk,mem_box,InBox] at h ⊢
  omega

/-- A largest-cardinality separated subfamily covers by doubled cubes. -/
theorem net (S : Finset Lattice) (L : ℕ) :
    ∃ T : Finset Lattice, T ⊆ S ∧ Separated L T ∧
      ∀ p ∈ S, ∃ q ∈ T, p-q ∈ box (2*L) := by
  classical
  let D := S.powerset.filter (Separated L)
  have hD : D.Nonempty := ⟨∅,by simp [D,Separated]⟩
  obtain ⟨T,hT,hmax⟩ := D.exists_max_image Finset.card hD
  obtain ⟨ht,hs⟩ := Finset.mem_filter.mp hT
  have hsub := Finset.mem_powerset.mp ht
  refine ⟨T,hsub,hs,?_⟩
  intro p hp
  by_contra! h
  have hn : p ∉ T := by
    intro hx
    apply h p hx
    rw [sub_self]
    exact mem_box.mpr (by unfold InBox;omega)
  have hi : insert p T ∈ D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hp hsub),?_⟩
    intro a ha' b hb' hne
    rcases Finset.mem_insert.mp ha' with rfl|ha <;> rcases Finset.mem_insert.mp hb' with rfl|hb
    · exact (hne rfl).elim
    · exact fun he => h b hb (reverse_box he)
    · exact h a ha
    · exact hs a ha b hb hne
  have he := hmax _ hi
  rw [Finset.card_insert_of_notMem hn] at he
  omega

theorem unscaled_dist {p q : Lattice} {L : ℕ} (h : p-q ∈ box (2*L)) :
    ‖(WithLp.toLp 2 (point p) : E) - WithLp.toLp 2 (point q)‖ ≤ 4*(L:ℝ) := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨x,y,z⟩
  simp only [Prod.mk_sub_mk,mem_box,InBox] at h
  have hs (u v : ℤ) (h₁ : -(2*(L:ℤ)) ≤ u-v) (h₂ : u-v ≤ 2*L) :
      ((u:ℝ)-v)^2 ≤ (2*(L:ℝ))^2 := by
    have h₁' : -(2*(L:ℝ)) ≤ (u:ℝ)-v := by exact_mod_cast h₁
    have h₂' : (u:ℝ)-v ≤ 2*(L:ℝ) := by exact_mod_cast h₂
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂') (sub_nonneg.mpr h₁')]
  obtain ⟨ha,hx,hb,hy,hc,hz⟩ := h
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 4*(L:ℝ)),
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  simp [point]
  nlinarith [hs a x ha hx,hs b y hb hy,hs c z hc hz]

theorem scaled_dist {p q : Lattice} {L d R : ℕ} (hd : 1 ≤ d) (hR : d ≤ R)
    (hL : L = R/d) (h : p-q ∈ box (2*L)) :
    dist (scaled R p) (scaled R q) ≤ 4 / (d:ℝ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hR' : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have h₁ : (L:ℝ) * d ≤ R := by
    exact_mod_cast (hL ▸ Nat.div_mul_le_self R d : L*d ≤ R)
  rw [dist_eq_norm,scaled,scaled,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (unscaled_dist h) (by positivity : 0 ≤ (R:ℝ)⁻¹)).trans ?_
  field_simp
  linarith

variable {A c : ℝ} {Y : Set E}

/-- This predicate only records approximation in one direction. The
function, lattice scale and inner cube may all depend on the mesh. -/
def Approx (Y : Set E) (A : ℝ) (d : ℕ) : Prop :=
  ∃ (R : ℕ) (r : ℤ) (u : Sparse3D.Field), d ≤ R ∧
    HarmonicIn (r+(↑(R/d):ℤ)) u ∧
    ((suppIn u (r+(↑(R/d):ℤ))).card : ℝ) ≤ A*(R:ℝ)^2 ∧
    ∀ x ∈ Y, ∃ p ∈ suppIn u r, dist x (scaled R p) ≤ 1/(d:ℝ)

theorem count_cost (hc : 0 < c) (ha : 0 ≤ A)
    {d R m : ℕ} (hd : 1 ≤ d) (hR : d ≤ R)
    (h : (m:ℝ) * (c*((R/d:ℕ):ℝ)^2) ≤ A*(R:ℝ)^2) :
    (m:ℝ) * (10/(d:ℝ))^2 ≤ 400*A/c := by
  let L := R/d
  have h₀ : 1 ≤ L := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hR)
  have h₁ : R < (L+1)*d := by
    rw [← Nat.div_lt_iff_lt_mul hd]
    exact Nat.lt_succ_self _
  have hb : (R:ℝ) ≤ 2 * (L:ℝ) * d := by
    exact_mod_cast (show R ≤ 2*L*d from h₁.le.trans (Nat.mul_le_mul_right _ (by omega)))
  have h₂ := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2) ha)
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hL' : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  change (m:ℝ) * (c*(L:ℝ)^2) ≤ A*(2*(L:ℝ)*d)^2 at h₂
  have h₃ : (m:ℝ) * c ≤ 4*A*(d:ℝ)^2 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hL')).mp
    linarith only [h₂]
  field_simp
  linarith only [h₃]

/-- The packing constant is uniform across all meshes. -/
theorem covers (G : Extension) (W : Wang) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Y : Set E} {A : ℝ}, 0 ≤ A → ∀ d : ℕ, 1 ≤ d → Approx Y A d →
      ∃ (T : Finset Lattice) (z : Lattice → E),
        (T.card:ℝ) * (10/(d:ℝ))^2 ≤ 400*A/c ∧
        ∀ x ∈ Y, ∃ p ∈ T, dist x (z p) ≤ 5/(d:ℝ) := by
  obtain ⟨c,hc,hpack⟩ := packing G W
  refine ⟨c,hc,?_⟩
  intro Y A ha d hd h
  obtain ⟨R,r,u,hR,hu,hb,happ⟩ := h
  have hl : 1 ≤ R/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hR)
  obtain ⟨T,ht,hs,hcov⟩ := net (suppIn u r) (R/d)
  refine ⟨T,scaled R,count_cost hc ha hd hR ((hpack _ hl r u hu T ht hs).trans hb),?_⟩
  intro x hx
  obtain ⟨p,hp,hx'⟩ := happ x hx
  obtain ⟨q,hq,hpq⟩ := hcov p hp
  refine ⟨q,hq,(dist_triangle x (scaled R p) (scaled R q)).trans ?_⟩
  exact (add_le_add hx' (scaled_dist hd hR rfl hpq)).trans_eq (by ring)

theorem diameter (z : E) (d : ℕ) :
    Metric.ediam (closedBall z (5/(d:ℝ))) ≤ ENNReal.ofReal (10/(d:ℝ)) := by
  apply Metric.ediam_le
  intro x hx y hy
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [mem_closedBall] at hx hy
  exact (dist_triangle_right _ _ _).trans ((add_le_add hx hy).trans_eq (by ring))

/-- Sum the squared diameters using the same normalization as mathlib's
Hausdorff measure. The estimate does not require distinct ball centers. -/
theorem cost (T : Finset Lattice) (z : Lattice → E) (d : ℕ) :
    ∑ p : ↥T, Metric.ediam (closedBall (z p) (5/(d:ℝ))) ^ (2:ℝ) ≤
      ENNReal.ofReal ((T.card:ℝ) * (10/(d:ℝ))^2) := by
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset ↥T)
    (fun p => Metric.ediam (closedBall (z p) (5/(d:ℝ))) ^ (2:ℝ))
    ((ENNReal.ofReal (10/(d:ℝ))) ^ (2:ℝ))
    (fun p _ => ENNReal.rpow_le_rpow (diameter _ _) (by norm_num))
  rw [Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,ENNReal.rpow_two] at h
  rwa [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity)]

/-- The numerical factor includes the conversion from the lattice cube
to Euclidean distance and the integer rounding of the tile radius. -/
theorem bound (G : Extension) (W : Wang) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Y : Set E} {A : ℝ}, 0 ≤ A →
      (∀ᶠ d : ℕ in atTop, Approx Y A d) → Slices.H 2 Y ≤ ENNReal.ofReal (400*A/c) := by
  obtain ⟨c,hc,hcover⟩ := covers G W
  refine ⟨c,hc,?_⟩
  intro Y A ha h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
  let d (n : ℕ) := n+N
  have he (n : ℕ) := hN (d n) (Nat.le_add_left _ _)
  choose T z hcost hcov using fun n => hcover ha (d n) (he n).2 (he n).1
  let t := fun (n : ℕ) (p : ↥(T n)) => closedBall (z n p) (5/(d n:ℝ))
  have hd : Tendsto (fun n => (d n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)
  have hr : Tendsto (fun n => ENNReal.ofReal (10/(d n:ℝ))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x:=(10:ℝ))).div_atTop hd)
  have ht (n) (p : ↥(T n)) : Metric.ediam (t n p) ≤ ENNReal.ofReal (10/(d n:ℝ)) :=
    diameter _ _
  have hs (n : ℕ) : Y ⊆ ⋃ p, t n p := by
    intro x hx
    obtain ⟨p,hp,hx'⟩ := hcov n x hx
    exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,mem_closedBall.mpr hx'⟩
  apply (Measure.hausdorffMeasure_le_liminf_sum 2 Y _ hr t
    (Eventually.of_forall ht) (Eventually.of_forall hs)).trans
  refine le_trans (liminf_le_liminf ?_) (liminf_const _).le
  exact Eventually.of_forall fun n => (cost (T n) (z n) (d n)).trans
    (ENNReal.ofReal_le_ofReal (hcost n))

theorem finite_area (G : Extension) (W : Wang) (ha : 0 ≤ A)
    (h : ∀ᶠ d : ℕ in atTop, Approx Y A d) : Slices.H 2 Y < ⊤ := by
  obtain ⟨_,_,hb⟩ := bound G W
  exact (hb ha h).trans_lt ENNReal.ofReal_lt_top

/-- Neighborhood formulation of local finiteness, including points away
from the limiting support. -/
theorem locally_finite (G : Extension) (W : Wang) {S : Set E}
    (h : ∀ y : E, ∃ r A : ℝ, 0 < r ∧ 0 ≤ A ∧
      ∀ᶠ d : ℕ in atTop, Approx (Metric.ball y r ∩ S) A d) :
    IsLocallyFiniteMeasure ((Slices.H 2).restrict S) := by
  constructor
  intro y
  obtain ⟨r,A,hr,ha,happ⟩ := h y
  refine ⟨Metric.ball y r,Metric.ball_mem_nhds y hr,?_⟩
  rw [Measure.restrict_apply measurableSet_ball]
  exact finite_area G W ha happ

/-- A compact inner piece. At scale R the outer cube has integer
radius b, with a fixed positive margin from the real cube of radius a.
Only pointwise approximation by support points is needed. -/
def InnerLimit (Y : Set E) (A : ℝ) : Prop :=
  ∃ (a ε : ℝ) (R : ℕ → ℕ) (b : ℕ → ℤ) (v : ℕ → Sparse3D.Field),
    0 < ε ∧ Tendsto R atTop atTop ∧
    (∀ x ∈ Y, ∀ i, |x i| ≤ a) ∧
    (∀ᶠ j in atTop, (a+ε) * (R j:ℝ) ≤ (b j:ℝ) ∧
      HarmonicIn (b j) (v j) ∧ ((suppIn (v j) (b j)).card:ℝ) ≤ A * (R j:ℝ)^2) ∧
    ∀ x ∈ Y, ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      ∃ p : Lattice, v j p ≠ 0 ∧ dist x (scaled (R j) p) < δ

lemma uniform_approx {R : ℕ → ℕ} {v : ℕ → Sparse3D.Field} (hY : IsCompact Y)
    (hp : ∀ x ∈ Y, ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      ∃ p : Lattice, v j p ≠ 0 ∧ dist x (scaled (R j) p) < δ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ x ∈ Y,
      ∃ p : Lattice, v j p ≠ 0 ∧ dist x (scaled (R j) p) ≤ δ := by
  have hcov : Y ⊆ ⋃ x : Y, Metric.ball x.val (δ/2) :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos hδ)⟩
  obtain ⟨T,hT⟩ := hY.elim_finite_subcover _ (fun _ => isOpen_ball) hcov
  have he : ∀ᶠ j in atTop, ∀ y ∈ T, ∃ p : Lattice, v j p ≠ 0 ∧
      dist y.val (scaled (R j) p) < δ/2 :=
    T.eventually_all.mpr (fun y _ => hp y y.property _ (half_pos hδ))
  filter_upwards [he] with j hj
  intro x hx
  obtain ⟨y,hxy⟩ := Set.mem_iUnion.mp (hT hx)
  obtain ⟨hy,hxy'⟩ := Set.mem_iUnion.mp hxy
  obtain ⟨p,hp',hy'⟩ := hj y hy
  exact ⟨p,hp',(dist_triangle x y.val _).trans (by linarith [mem_ball.mp hxy'])⟩

lemma inside {x : E} {a δ : ℝ} {r : ℤ} {R : ℕ} {p : Lattice}
    (hR : 0 < R) (hx : ∀ i, |x i| ≤ a) (hp : dist x (scaled R p) ≤ δ)
    (hr : (a+δ)*(R:ℝ) ≤ r) : p ∈ box r := by
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have h (i : Fin 3) : |point p i| ≤ (r:ℝ) := by
    have hd := (PiLp.dist_apply_le x (scaled R p) i).trans hp
    rw [Real.dist_eq] at hd
    have he : |scaled R p i| ≤ a+δ := by
      have he' := abs_sub_abs_le_abs_sub (scaled R p i) (x i)
      rw [abs_sub_comm] at he'
      linarith [hx i]
    change |(R:ℝ)⁻¹ * point p i| ≤ a+δ at he
    rw [abs_mul,abs_of_pos (inv_pos.mpr hR'),← div_eq_inv_mul,div_le_iff₀ hR'] at he
    exact he.trans hr
  rcases p with ⟨x₁,x₂,x₃⟩
  have h₁ := abs_le.mp (h 0)
  have h₂ := abs_le.mp (h 1)
  have h₃ := abs_le.mp (h 2)
  simp [point] at h₁ h₂ h₃
  rw [mem_box,InBox]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast h₁.1
  · exact_mod_cast h₁.2
  · exact_mod_cast h₂.1
  · exact_mod_cast h₂.2
  · exact_mod_cast h₃.1
  · exact_mod_cast h₃.2

theorem InnerLimit.approx (h : InnerLimit Y A) (hY : IsCompact Y) :
    ∀ᶠ d : ℕ in atTop, Approx Y A d := by
  obtain ⟨a,ε,R,b,v,hε,hR,hx,hb,hp⟩ := h
  have ht : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds (half_pos hε))] with d hd hn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨j,⟨h₁,hu,hcard⟩,h₂,happ⟩ :=
    (hb.and ((hR.eventually (eventually_ge_atTop d)).and
      (uniform_approx hY hp (by positivity : 0 < 1/(d:ℝ))))).exists
  let L := R j / d
  let r := b j - (L:ℤ)
  have he : r + (↑(R j / d):ℤ) = b j := sub_add_cancel _ _
  refine ⟨R j,r,v j,h₂,he.symm ▸ hu,?_,?_⟩
  · rw [he]
    exact hcard
  intro x hxx
  obtain ⟨p,hp',hx'⟩ := happ _ hxx
  refine ⟨p,Finset.mem_filter.mpr ⟨inside (by omega) (hx x hxx) hx' ?_,hp'⟩,hx'⟩
  have h₃ : (L:ℝ) ≤ 1/(d:ℝ) * R j := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self (R j) d
  unfold r
  rw [Int.cast_sub,Int.cast_natCast]
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg (R j))]

/-- Application to compact pieces of a support limit. -/
theorem InnerLimit.finite (G : Extension) (W : Wang)
    (h : InnerLimit Y A) (hY : IsCompact Y) (ha : 0 ≤ A) :
    Slices.H 2 Y < ⊤ :=
  finite_area G W ha (h.approx hY)

/-- Local finiteness on the open domain of convergence. The closure
hypothesis only concerns intersections of S with compact inner pieces.
No bound near the exterior boundary is required. -/
theorem finite_area_in (G : Extension) (W : Wang) {Ω S : Set E}
    (ho : IsOpen Ω)
    (hc : ∀ K : Set E, IsCompact K → K ⊆ Ω → IsCompact (K ∩ S))
    (h : ∀ K : Set E, IsCompact K → K ⊆ Ω →
      ∃ A : ℝ, 0 ≤ A ∧ InnerLimit (K ∩ S) A) :
    IsLocallyFiniteMeasure (((Slices.H 2).restrict S).comap (Subtype.val : Ω → E)) := by
  constructor
  intro x
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds x.property)
  have hk := isCompact_closedBall x.val r
  obtain ⟨A,ha,hl⟩ := h _ hk hs
  refine ⟨Subtype.val ⁻¹' closedBall x.val r,
    continuous_subtype_val.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hr),?_⟩
  rw [(MeasurableEmbedding.subtype_coe ho.measurableSet).comap_apply]
  apply lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _))
  rw [Measure.restrict_apply measurableSet_closedBall]
  exact hl.finite G W (hc _ hk hs) ha

end Sparse3D.FiniteArea
