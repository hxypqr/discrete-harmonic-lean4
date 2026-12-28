import Sparse3D.PortWalk

/-!
# A common passage from lattice displacements to limit displacements

The test function is allowed to have either sign. Its change on the
lattice can absorb errors proportional to the base point error.
-/
noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling


abbrev Lip (f : E → ℝ) (K : ℝ) := ∀ y z, |f y - f z| ≤ K * dist y z

structure Gain (x : E) (f : E → ℝ) (K c : ℝ) : Prop where
  bounded : Lip f K
  lip_pos : 0 < K
  rate : 0 < c
  move : ∀ (u : Field) (R k : ℕ) (p : Lattice), 0 < R → p ∈ box (21*R) →
    2*k ≤ R → HarmonicIn (26*R) u → u p ≠ 0 →
    ∃ q ∈ box (2*k), u (p+q) ≠ 0 ∧
      f (scaled R (p+q)) ≥ f x + c * ((k:ℝ)/R) - K*dist (scaled R p) x

variable {X : Set E} {R : ℕ → ℕ} {a : ℕ} {u : ℕ → Field}
    {x : E} {f : E → ℝ} {K c : ℝ}

theorem Gain.limit (hf : Gain x f K c) (ha : 22 ≤ a) (ht : Thin R u)
    (hl : Limit R u a X) (hx : x ∈ X) (hx' : dist x 0 < 41/2)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ y ∈ X, dist y x < r ∧ f x + c*r/32 ≤ f y := by
  have hK := hf.lip_pos
  have hc := hf.rate
  let ε := min (r/8) (c*r/(128*K))
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : ε ≤ r/8 := min_le_left _ _
  have he₂ := (le_div_iff₀ (show 0 < 128*K by positivity)).mp
    (show ε ≤ c*r/(128*K) from min_le_right _ _)
  have hR : Tendsto (fun n => (R n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht.1
  obtain ⟨n,hn,h₁,h₂⟩ := ((hR.eventually (eventually_gt_atTop (16/r))).and
    (hl.near ε he)).exists
  have hn' : (0:ℝ) < R n := lt_trans (by positivity) hn
  have hn₀ : 0 < R n := by exact_mod_cast hn'
  rw [div_lt_iff₀ hr] at hn
  obtain ⟨p,hp,hd⟩ := h₁ x hx
  have hb : p ∈ box (21*R n) := by
    have h : dist (scaled (R n) p) 0 ≤ 21 :=
      by linarith [dist_triangle (scaled (R n) p) x 0]
    have hb := (scaled_box (a:=21) (p:=p) hn₀).mpr (fun i => by
      simpa using (coord (scaled (R n) p) 0 i).trans h)
    simpa using hb
  let k := ⌊r*(R n:ℝ)/8⌋₊
  have hhi : (k:ℝ) ≤ r*R n/8 := Nat.floor_le (by positivity)
  have hk : 2*k ≤ R n := by exact_mod_cast (show 2*(k:ℝ) ≤ R n by nlinarith)
  have hlo : r/16 ≤ (k:ℝ)/R n := by
    have h : r*R n/8 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hn']
    linarith
  obtain ⟨q,hq,hv,hw⟩ := hf.move _ _ k _ hn₀ hb hk (ht.2.1 n) (Finset.mem_filter.mp hp).2
  have hmul : 21*(R n:ℤ) + 2*k ≤ (a:ℤ)*R n := by
    have hh := Nat.mul_le_mul_right (R n) ha
    omega
  obtain ⟨y,hy,hy'⟩ := h₂ (p+q) (supp_mono _ hmul (Finset.mem_filter.mpr ⟨plus_box hb hq,hv⟩))
  refine ⟨y,hy,?_,?_⟩
  · have h₃ := (dist_add (R:=R n) (L:=k) p hq).trans
      (show 4*(k:ℝ)/R n ≤ r/2 from (div_le_iff₀ hn').mpr (by linarith))
    linarith [dist_triangle_left y x (scaled (R n) (p+q)),
      dist_triangle (scaled (R n) (p+q)) (scaled (R n) p) x]
  · linarith only [he₂,hw,mul_le_mul_of_nonneg_left hlo hc.le,
      mul_le_mul_of_nonneg_left hd.le hK.le, mul_le_mul_of_nonneg_left hy'.le hK.le,
      (abs_le.mp (hf.bounded (scaled (R n) (p+q)) y)).2,mul_pos hc hr]

def taxi (x : E) := |x 0| + |x 1| + |x 2|

lemma entry_scaled (R : ℕ) (q : Lattice) (i : Fin 3) :
    scaled R q i = entry q i / R := by
  rw [scaled_apply]; fin_cases i <;> simp [External.point,entry]

lemma taxi_scaled (R : ℕ) (q : Lattice) :
    taxi (scaled R q) = (taxicab q : ℝ)/R := by
  unfold taxi
  simp only [entry_scaled,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) R),← add_div]
  rcases q with ⟨a,b,c⟩
  simp [entry,taxicab]

lemma cone_norm {v : E} {s : ℝ} {i : Fin 3}
    (hs : s = 1 ∨ s = -1) (ht : taxi v ≤ 2 * (s*v i)) :
    ‖v‖ ≤ (3/2) * (s * v i) := by
  have hn : |v i| = s * v i := by
    have hn : |v i| ≤ taxi v := by
      fin_cases i <;> simp only [taxi,Fin.reduceFinMk] <;>
        linarith [abs_nonneg (v 0),abs_nonneg (v 1),abs_nonneg (v 2)]
    rcases hs with rfl|rfl
    · rw [one_mul]; rw [one_mul] at ht
      exact abs_of_nonneg (by linarith [abs_nonneg (v i)])
    · rw [neg_one_mul]; rw [neg_one_mul] at ht
      exact abs_of_nonpos (by linarith [abs_nonneg (v i)])
  rw [← hn,← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (3/2:ℝ)*|v i|),
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  rw [← hn] at ht
  have ha {a b c : ℝ} (h : |b| + |c| ≤ |a|) : b^2 + c^2 ≤ a^2 := by
    nlinarith [sq_abs a,sq_abs b,sq_abs c,mul_nonneg (abs_nonneg b) (abs_nonneg c),
      pow_le_pow_left₀ (add_nonneg (abs_nonneg b) (abs_nonneg c)) h 2]
  unfold taxi at ht
  fin_cases i <;> simp only [Fin.reduceFinMk] at ht ⊢
  · nlinarith [ha (a:=v 0) (b:=v 1) (c:=v 2) (by linarith),sq_abs (v 0)]
  · nlinarith [ha (a:=v 1) (b:=v 0) (c:=v 2) (by linarith),sq_abs (v 1)]
  · nlinarith [ha (a:=v 2) (b:=v 0) (c:=v 1) (by linarith),sq_abs (v 2)]

end Sparse3D.Blowup
