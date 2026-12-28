import Sparse3D.PacketScale
import Sparse3D.SectionCut
import Sparse3D.Normal

/-! Construction of slice continua from the finite two-layer estimate. -/
noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling


theorem section_escape (H : Packet) : EscapeInput := by
  intro R u a X ha _ ht hl x hx p hp hd i
  by_contra h
  obtain ⟨K,δ,η,hc⟩ := collar_exists hl.compact hp h
  have hδ := hc.width
  have hη := hc.depth
  let ε := min (δ/32) (η/4)
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : ε ≤ δ/32 := min_le_left _ _
  have he₂ : ε ≤ η/4 := min_le_right _ _
  obtain ⟨n,⟨hr,hstep,N,h₀,h₁,h₂,h₃⟩,hX,hY⟩ :=
    ((packet_scale ht he).and (hl.near ε he)).exists
  obtain ⟨b,hb,hb'⟩ := hX p hp
  let z := scaled (R n)
  have hpos (q : Lattice) (hq : z q ∈ thickening (δ/4) K) (hu : u n q ≠ 0) :
      q ∈ suppIn (u n) (21*R n) := by
    obtain ⟨w,hw,hw'⟩ := mem_thickening_iff.mp hq
    have hclose := mem_ball.mp (hc.small (mem_thickening_iff.mpr
      ⟨w,hw,show dist (z q) w < δ by linarith⟩))
    have hdist : dist (z q) 0 ≤ 21 := by
      linarith [dist_triangle (z q) p 0,dist_triangle p x 0,mem_ball.mp hx.1]
    have hbox := (scaled_box (a:=21) (p:=q) hr).mpr (fun i => by
      simpa using (coord (z q) 0 i).trans hdist)
    exact Finset.mem_filter.mpr ⟨by simpa using hbox,hu⟩
  let B := (suppIn (u n) (21*R n)).filter fun q =>
    layers i b q ∧ z q ∈ thickening (δ/4) K
  have hb₀ : z b ∈ thickening (δ/4) K :=
    mem_thickening_iff.mpr ⟨p,hc.center,hb'.trans_le (by linarith)⟩
  apply h₃.not_ge
  apply H _ _ _ i b B h₀ h₁ (ht.2.1 n)
  · exact Finset.mem_filter.mpr ⟨hpos _ hb₀ (Finset.mem_filter.mp hb).2,.inl rfl,hb₀⟩
  · intro q hq
    exact ⟨(Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2.1⟩
  intro q hq w hw hw' hw''
  have hle : 22*(R n:ℤ) ≤ (a:ℤ)*R n := by exact_mod_cast Nat.mul_le_mul_right (R n) ha
  obtain ⟨y,hy,hy'⟩ := hY w (supp_mono _ hle hw)
  change dist (z w) y < ε at hy'
  have hys : |y i - p i| < η := by
    have hcoord := nearby_layers (R:=R n) hw'
    change |z w i - z b i| ≤ _ at hcoord
    change dist (z b) p < ε at hb'
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp (coord (z w) y i),
      abs_le.mp (coord (z b) p i),abs_le.mp hcoord]
  obtain ⟨t,ht',ht''⟩ := mem_thickening_iff.mp (Finset.mem_filter.mp hq).2.2
  have hwhy : dist (z w) (z q) < ε := by
    have hw₀ : w-q ∈ box (2*(↑(2*N+1:ℕ):ℤ)) := by
      rwa [show 2*(↑(2*N+1:ℕ):ℤ) = 4*N+2 by omega]
    have hdist := dist_add (R:=R n) (L:=2*N+1) q hw₀
    rw [add_sub_cancel] at hdist
    refine hdist.trans_lt (lt_of_le_of_lt ?_ h₂)
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    linarith [show (4:ℝ) ≤ N by exact_mod_cast h₀]
  have hy₀ : y ∈ thickening (δ/2) K := by
    refine mem_thickening_iff.mpr ⟨t,ht',?_⟩
    linarith [dist_triangle (z w) (z q) t,dist_triangle_left y t (z w)]
  obtain ⟨t',ht₀,ht₁⟩ := mem_thickening_iff.mp (hc.gap y hy hys hy₀)
  have hw₁ : z w ∈ thickening (δ/4) K := mem_thickening_iff.mpr
    ⟨t',ht₀,by linarith [dist_triangle (z w) y t']⟩
  exact Finset.mem_filter.mpr ⟨hpos w hw₁ (Finset.mem_filter.mp hw).2,hw',hw₁⟩

theorem order_of_packet
    (G : External.Extension) (W : External.Wang) (C : Coarea)
    (P : Parametrization) (B : TangentField) (D₀ : Decomposition) (M : Approximation)
    (H : Packet) : UniformOrder :=
  uniform_order G W C P B D₀ M (section_escape H)

theorem inverse_of_packet
    (G : External.Extension) (W : External.Wang) (C : Coarea)
    (P : Parametrization) (B : TangentField) (D₀ : Decomposition) (M : Approximation)
    (H : Packet) : LocalInverse :=
  inverse_of_order (order_of_packet G W C P B D₀ M H)

end Sparse3D.Blowup
