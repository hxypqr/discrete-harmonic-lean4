import Sparse3D.CompactLimit

/-! Characteristic affine tangent planes give literal integer slabs
about nearby support points, with all rounding errors accounted for. -/

noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling

def offset (e : Dir) (x : E) : ℝ :=
  match e with
  | .xy => x 0 - x 1
  | .xy' => x 0 + x 1
  | .xz => x 0 - x 2
  | .xz' => x 0 + x 2
  | .yz => x 1 - x 2
  | .yz' => x 1 + x 2

lemma offset_bound (e : Dir) (x y : E) :
    |offset e x - offset e y| ≤ 2 * dist x y := by
  have ha := abs_le.mp (coord x y 0)
  have hb := abs_le.mp (coord x y 1)
  have hc := abs_le.mp (coord x y 2)
  cases e <;> simp only [offset,abs_le] <;> constructor <;> linarith

lemma offset_shift (e : Dir) (R : ℕ) (p : Lattice) (x y z : ℤ) :
    offset e (scaled R (p + e.pull (x,y,z))) - offset e (scaled R p) =
      ((x:ℝ)-y)/R := by
  cases e <;> simp [offset,scaled_apply,External.point,Dir.pull] <;> ring

def Characteristic (P : Set E) (x : E) : Prop :=
  ∃ e : Dir, ∀ y ∈ P, offset e y = offset e x

def FlatAt (S : Set E) (x : E) : Prop :=
  ∃ e : Dir, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ y ∈ innerCube x r ∩ S,
    |offset e y - offset e x| ≤ r / 65536

lemma flat_of_tangent {V : Submodule ℝ E} {S : Set E} {x : E}
    (hc : Characteristic (translatedPlane x V) x)
    (ht : StrongTangent S x (translatedPlane x V)) : FlatAt S x := by
  obtain ⟨e,he⟩ := hc
  refine ⟨e,?_⟩
  filter_upwards [ht (1/131072) (by norm_num)] with r hr y hy
  have hn : (translatedPlane x V).Nonempty :=
    ⟨x,by simp [translatedPlane]⟩
  obtain ⟨z,hz,h⟩ := (Metric.infDist_lt_iff hn).mp (hr y hy)
  rw [← he z hz]
  linarith [offset_bound e y z]

lemma floor_data {r : ℝ} {R A j : ℕ} (hr : 0 < r) (hr' : r ≤ 1)
    (hR : 4096 ≤ r * R) (hsmall : 12*(j:ℝ)/R < r/1024)
    (hbig : 1024*(A:ℝ) ≤ j*r^2) :
    let L := ⌊r*R/8⌋₊
    256 ≤ L ∧ L ≤ R ∧ 64*j ≤ L ∧ 4*(A*R^2) ≤ j*L^2 ∧
    r*R/16 ≤ (L:ℝ) ∧ (L:ℝ) ≤ r*R/8 := by
  let L := ⌊r*R/8⌋₊
  have hp : (0:ℝ) < R := by nlinarith
  have hlo : r*R/16 ≤ (L:ℝ) := by
    have h : r*R/8 < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hhi : (L:ℝ) ≤ r*R/8 := Nat.floor_le (by positivity)
  refine ⟨?_,?_,?_,?_,hlo,hhi⟩
  · exact_mod_cast (show 256 ≤ (L:ℝ) by linarith)
  · exact_mod_cast (show (L:ℝ) ≤ R by nlinarith)
  · rw [div_lt_iff₀ hp] at hsmall
    exact_mod_cast (show 64*(j:ℝ) ≤ L by linarith)
  · have hh := mul_le_mul_of_nonneg_right hbig (sq_nonneg (R:ℝ))
    have hhh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2)
      (Nat.cast_nonneg (α:=ℝ) j)
    exact_mod_cast (show 4*((A:ℝ)*R^2) ≤ (j:ℝ)*L^2 by linarith only [hh,hhh])

def window (X : Set E) := Metric.ball (0:E) 20 ∩ X

lemma center_box {p : Lattice} {R : ℕ} {x : E} (hr : 0 < R) (hx : dist x 0 < 19)
    (hp : dist (scaled R p) x < 1) : p ∈ box (20*R) := by
  have hd : dist (scaled R p) 0 < 20 := by linarith [dist_triangle (scaled R p) x 0]
  have hh := (scaled_box (a:=20) (p:=p) hr).mpr (fun i => by
    simpa using (show |scaled R p i - (0:E) i| ≤ 20 from
      (coord _ _ i).trans hd.le))
  simpa using hh

lemma narrow_transfer {R L : ℕ} {u : Field} {r : ℝ} {x : E} {X : Set E}
    {e : Dir} (hr : 0 < r) (hr' : r ≤ 1/4) (hR : 0 < R)
    (hl : r*R/16 ≤ (L:ℝ)) (hu : (L:ℝ) ≤ r*R/8)
    (hx : dist x 0 < 19) (hfit : ∀ y ∈ innerCube x r ∩ window X,
      |offset e y - offset e x| ≤ r / 65536)
    (hnear : ∀ p ∈ suppIn u (23*R), ∃ y ∈ X, dist (scaled R p) y < r / 65536)
    {p : Lattice} (hp : dist (scaled R p) x < r/65536) :
    Narrow (chart p e u) L 0 := by
  have hr0 : (0:ℝ) < R := by exact_mod_cast hR
  have hLR : L ≤ R := by exact_mod_cast (show (L:ℝ) ≤ R by nlinarith)
  have hc := center_box hR hx (lt_trans hp (by linarith))
  intro a b c hq hn
  let q := e.pull (a,b,c)
  have hq' : q ∈ box L := (e.box_pull _ _).mpr (mem_box.mpr hq)
  have hmem : p+q ∈ suppIn u (23*R) :=
    supp_mono _ (show 20*(R:ℤ)+L ≤ 23*R by omega)
      (Finset.mem_filter.mpr ⟨plus_box hc hq',hn⟩)
  obtain ⟨y,hy,hd⟩ := hnear _ hmem
  have hq2 : q ∈ box (2*L) := by
    rw [e.box_pull,mem_box]
    unfold InBox at *
    omega
  have hl' := dist_add (R:=R) (L:=L) p hq2
  have hd' : dist y x ≤ r := by
    have hb : 4*(L:ℝ)/R ≤ r/2 := (div_le_iff₀ hr0).mpr (by linarith)
    have hm := dist_triangle (scaled R (p+q)) (scaled R p) x
    linarith [dist_triangle_left y x (scaled R (p+q))]
  have hj : y ∈ innerCube x r ∩ window X :=
    ⟨fun i => (coord _ _ i).trans hd',mem_ball.mpr
      (by linarith [dist_triangle y x 0]),hy⟩
  have hf := abs_le.mp (hfit y hj)
  have h₁ := abs_le.mp (offset_bound e (scaled R (p+q)) y)
  have h₂ := abs_le.mp (offset_bound e (scaled R p) x)
  have hw : |((a:ℝ)-b)/R| ≤ r/2048 := by
    rw [← offset_shift e R p a b c,abs_le]
    change -(r / 2048) ≤ offset e (scaled R (p+q)) - offset e (scaled R p) ∧
      offset e (scaled R (p+q)) - offset e (scaled R p) ≤ r/2048
    constructor <;> linarith
  rw [abs_div,abs_of_pos hr0,div_le_iff₀ hr0] at hw
  rw [sub_zero]
  exact_mod_cast (show 128*|(a:ℝ)-b| ≤ L by linarith)

end Sparse3D.Blowup
