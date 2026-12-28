import Sparse3D.Ports

/-! A linear escape rate rules out a proposed normal to any strong tangent. -/
noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling


def form (v x : E) := v 0 * x 0 + v 1 * x 1 + v 2 * x 2
def lipConst (v : E) := taxi v + 1

lemma form_add (v x y : E) : form v (x+y) = form v x + form v y := by
  simp [form]; ring

lemma form_lip (v : E) : Lip (form v) (lipConst v) := by
  intro x y
  have h (i : Fin 3) := abs_le.mp (show |v i * (x i-y i)| ≤ |v i| * dist x y from by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (coord x y i) (abs_nonneg _))
  unfold form lipConst taxi
  rw [abs_le]
  constructor <;> linarith [h 0,h 1,h 2,dist_nonneg (x:=x) (y:=y)]

def Motion (v : E) (c : ℝ) : Prop :=
  ∀ (u : Field) (R k : ℕ) (p : Lattice), 0 < R → p ∈ box (21*R) →
    2*k ≤ R → HarmonicIn (26*R) u → u p ≠ 0 →
    ∃ q ∈ box (2*k), u (p+q) ≠ 0 ∧ c * ((k:ℝ)/R) ≤ |form v (scaled R q)|

theorem incompatible {R : ℕ → ℕ} {u : ℕ → Field} {X : Set E} {x : E}
    {V : Submodule ℝ E} {v : E} (ht : Thin R u) (hl : Limit R u 23 X)
    (hx : x ∈ window X) (htan : StrongTangent (window X) x (translatedPlane x V))
    (hv : ∀ y ∈ translatedPlane x V, form v y = form v x) :
    ∀ c : ℝ, 0 < c → ¬Motion v c := by
  intro c hc hm
  let K := lipConst v
  have hK : 0 < K := by unfold K lipConst taxi; positivity
  let f (z : E) := |form v z - form v x|
  have hf : Gain x f K c := by
    refine ⟨?_,hK,hc,?_⟩
    · intro y z
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
        rw [sub_sub_sub_cancel_right]
        exact form_lip v y z)
    · intro u R k p hr hp hk hh hn
      obtain ⟨q,hq,hu,hw⟩ := hm u R k p hr hp hk hh hn
      refine ⟨q,hq,hu,?_⟩
      simp only [f,sub_self,abs_zero,zero_add,scaled_add,form_add]
      have h := abs_add_le (form v (scaled R p)+form v (scaled R q)-form v x)
        (-(form v (scaled R p)-form v x))
      rw [show ∀ a b d : ℝ, a+b-d + -(a-d) = b by intros; ring,abs_neg] at h
      unfold K
      linarith only [h,hw,form_lip v (scaled R p) x]
  have hd : dist x 0 < 20 := mem_ball.mp hx.1
  obtain ⟨r,hr,h₀,h₁⟩ := ((htan (c/(64*K)) (by positivity)).and
    (Ioo_mem_nhdsGT (show 0 < min 1 (20-dist x 0) by positivity))).exists
  obtain ⟨y,hy,hy',hfy⟩ := hf.limit (by norm_num) ht hl hx.2 (by linarith) h₀
    (h₁.le.trans (min_le_left _ _))
  have hy'' : y ∈ window X := ⟨mem_ball.mpr (by
    linarith [dist_triangle y x 0, h₁.trans_le (min_le_right _ _)]),hy⟩
  obtain ⟨z,hz,hdz⟩ := (Metric.infDist_lt_iff
    (show (translatedPlane x V).Nonempty from ⟨x,by simp [translatedPlane]⟩)).mp
    (hr y ⟨fun i => (coord y x i).trans hy'.le,hy''⟩)
  have hfz : f z = 0 := by simp [f,hv z hz]
  have hfx : f x = 0 := by simp [f]
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity : 0 < 64*K)] at hdz
  linarith only [hfx,hfz,hdz,hfy,(abs_le.mp (hf.bounded y z)).2,mul_pos hc h₀]

lemma dominant_estimate {a b c d e f t : ℝ} (h₁ : |b| ≤ t) (h₂ : |c| ≤ t)
    (hd : |e| + |f| ≤ d) : (|a| - t)*d ≤ |a*d+b*e+c*f| := by
  have ht : 0 ≤ t := le_trans (abs_nonneg b) h₁
  have hn : 0 ≤ d := (add_nonneg (abs_nonneg e) (abs_nonneg f)).trans hd
  have hl := abs_sub_abs_le_abs_sub (a*d) (-(b*e+c*f))
  rw [abs_neg,sub_neg_eq_add,← add_assoc,abs_mul,abs_of_nonneg hn] at hl
  have hu := abs_add_le (b*e) (c*f)
  rw [abs_mul,abs_mul] at hu
  linarith only [hl,hu,mul_le_mul_of_nonneg_left hd ht,
    mul_le_mul_of_nonneg_right h₁ (abs_nonneg e),mul_le_mul_of_nonneg_right h₂ (abs_nonneg f)]

theorem dominant {v : E} (i : Fin 3) {t : ℝ} (ht : t < |v i|)
    (hb : ∀ j, j ≠ i → |v j| ≤ t) : Motion v (|v i|-t) := by
  intro u R k p hr hp hk hh hn
  obtain ⟨q,hq,hu,h₁,_,h₂⟩ := directed_walk (k:=k) (hh.mono (by omega)) hp hn i
    (s:=1) (.inl rfl)
  obtain ⟨hl,hw⟩ := step_scaled (k:=k) hr h₁ h₂
  simp only [Int.cast_one,one_mul] at hl hw
  refine ⟨q,hq,hu,(mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.le)).trans ?_⟩
  let w := scaled R q
  change taxi w ≤ 2 * w i at hw
  change (|v i|-t) * w i ≤ |form v w|
  unfold taxi at hw
  unfold form
  fin_cases i <;> simp only [Fin.reduceFinMk] at hw hb ⊢
  · exact dominant_estimate (hb 1 (by decide)) (hb 2 (by decide)) (by linarith [le_abs_self (w 0)])
  · rw [add_comm (v 0 * w 0) (v 1 * w 1)]
    exact dominant_estimate (hb 0 (by decide)) (hb 2 (by decide)) (by linarith [le_abs_self (w 1)])
  · rw [add_comm _ (v 2 * w 2),← add_assoc]
    exact dominant_estimate (hb 0 (by decide)) (hb 1 (by decide)) (by linarith [le_abs_self (w 2)])

end Sparse3D.Blowup
