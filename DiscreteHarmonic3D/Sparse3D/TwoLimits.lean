import Sparse3D.CompactLimit
import Sparse3D.BadScale

/-!
# Joint extraction at orders zero and j

The high-order limit lies inside the original compact support limit.
The latter has finite area by the two lattice estimates.
-/

noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling


variable {A : ℕ} {R j : ℕ → ℕ} {u : ℕ → Field} {X Y : Set E}

def high (j : ℕ → ℕ) (u : ℕ → Field) (n : ℕ) : Field := D^[j n] (u n)

/-- A local support limit for a sequence of density tending to zero in volume. -/
def Thin (R : ℕ → ℕ) (v : ℕ → Field) : Prop :=
  Tendsto R atTop atTop ∧ (∀ n, HarmonicIn (26*R n) (v n)) ∧
    ∀ M : ℕ, ∀ᶠ n in atTop, M * (suppIn (v n) (26*R n)).card ≤ R n ^ 3

structure Pair (A : ℕ) (R j : ℕ → ℕ) (u : ℕ → Field) (X Y : Set E) : Prop where
  scale : Tendsto R atTop atTop
  order : Tendsto j atTop atTop
  fail : ∀ n, Failure A (R n) (j n) (u n)
  original : Limit R u 23 X
  final : Limit R (high j u) 22 Y

lemma Pair.pos (h : Pair A R j u X Y) (n : ℕ) : 0 < R n := by
  have := (h.fail n).long
  omega

theorem extract_pair (h : ¬UniformOrder) :
    ∃ A R j u X Y, Pair A R j u X Y := by
  obtain ⟨A,R,j,u,hr,hj,hf⟩ := bad_sequence h
  have hp (n) : 0 < R n := by have := (hf n).long; omega
  have hy (n) : (suppIn (high j u n) ((↑(22:ℕ):ℤ)*R n)).Nonempty := by
    obtain ⟨p,hp,hn⟩ := (hf n).witness
    exact ⟨p,supp_mono _ (by omega : 10*(R n:ℤ) ≤ (↑(22:ℕ):ℤ)*R n)
      (Finset.mem_filter.mpr ⟨hp,hn⟩)⟩
  have hx (n) : (suppIn (u n) ((↑(23:ℕ):ℤ)*R n)).Nonempty := by
    obtain ⟨p,hp,hn⟩ := (hf n).witness
    obtain ⟨q,hq,hu⟩ := backward hn
    have := (hf n).long
    exact ⟨p+q,supp_mono _ (by omega : 10*(R n:ℤ)+6*j n ≤ (↑(23:ℕ):ℤ)*R n)
      (Finset.mem_filter.mpr ⟨plus_box hp hq,hu⟩)⟩
  obtain ⟨X,φ,hφ,hX⟩ := compact_limit hp hx
  obtain ⟨Y,ψ,hψ,hY⟩ := compact_limit (R:=R ∘ φ) (u:=high j u ∘ φ) (a:=22)
    (fun n => hp (φ n)) (fun n => hy (φ n))
  let f := φ ∘ ψ
  exact ⟨A,R ∘ f,j ∘ f,u ∘ f,X,Y,hr.comp (hφ.comp hψ).tendsto_atTop,
    hj.comp (hφ.comp hψ).tendsto_atTop,fun n => hf _,hX.comp hψ,hY⟩

theorem Pair.thin_zero (h : Pair A R j u X Y) : Thin R u := by
  refine ⟨h.scale,fun n => (h.fail n).harm.mono (by have := h.pos n; omega),fun M => ?_⟩
  filter_upwards [h.scale.eventually (eventually_ge_atTop (M*A))] with n hn
  have hb := (Finset.card_le_card (supp_mono (u n)
    (show 26*(R n:ℤ) ≤ 30*R n by omega))).trans (h.fail n).budget
  refine (Nat.mul_le_mul_left _ hb).trans ?_
  rw [← mul_assoc, show R n ^ 3 = R n * R n ^ 2 by ring]
  exact Nat.mul_le_mul_right _ hn

theorem Pair.thin_last (h : Pair A R j u X Y) : Thin R (high j u) := by
  refine ⟨h.scale,fun n => (h.fail n).harmonic,fun M => ?_⟩
  filter_upwards [h.order.eventually (eventually_ge_atTop M)] with n hn
  exact (Nat.mul_le_mul_right _ (show M ≤ j n + 1 by omega)).trans (h.fail n).subcubic

theorem Pair.nearby (h : Pair A R j u X Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 12*(j n : ℝ) / R n < ε := by
  have ht : Tendsto (fun n => (j n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.order
  filter_upwards [ht.eventually (eventually_gt_atTop (12/ε))] with n hn
  have hp := h.pos n
  have hj : (0:ℝ) < j n := lt_trans (by positivity) hn
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hp)]
  have hw : (j n : ℝ)^2 ≤ R n := by
    exact_mod_cast (show j n ^ 2 ≤ R n from
      (Nat.pow_le_pow_left (show j n ≤ j n+1 by omega) 2).trans (by have := (h.fail n).wide; omega))
  have hl := (div_lt_iff₀ hε).mp hn
  nlinarith only [mul_lt_mul_of_pos_right hl hj, mul_le_mul_of_nonneg_left hw hε.le]

theorem Pair.subset (h : Pair A R j u X Y) : Y ⊆ X := by
  intro x hx
  apply h.original.compact.isClosed.closure_eq.subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨n,hn,hy,hx'⟩ := ((h.nearby hp).and ((h.final.near _ hp).and
    (h.original.near _ hp))).exists
  obtain ⟨p,hp',hd⟩ := hy.1 x hx
  obtain ⟨hb,hv⟩ := Finset.mem_filter.mp hp'
  obtain ⟨q,hq,hq'⟩ := backward (j:=j n) (u:=u n) hv
  have := (h.fail n).long
  have ht : p+q ∈ suppIn (u n) ((↑(23:ℕ):ℤ)*R n) :=
    supp_mono _ (by omega : (↑(22:ℕ):ℤ)*R n+6*j n ≤ (↑(23:ℕ):ℤ)*R n)
      (Finset.mem_filter.mpr ⟨plus_box hb hq,hq'⟩)
  obtain ⟨y,hy',hd'⟩ := hx'.2 _ ht
  refine ⟨y,hy',?_⟩
  have he := dist_add (R:=R n) (L:=3*j n) p (by
    rw [show 2*(↑(3*j n:ℕ):ℤ) = 6*j n by omega]; exact hq : q ∈ box (2*(↑(3*j n:ℕ):ℤ)))
  push_cast at he
  rw [← mul_assoc, show (4:ℝ)*3=12 by norm_num] at he
  have h₁ := dist_triangle_right x y (scaled (R n) (p+q))
  rw [dist_comm (scaled (R n) p) x] at hd
  rw [dist_comm (scaled (R n) (p+q)) y] at hd'
  rw [dist_comm (scaled (R n) (p+q)) (scaled (R n) p)] at he
  linarith [dist_triangle x (scaled (R n) p) (scaled (R n) (p+q))]

theorem Pair.central (h : Pair A R j u X Y) :
    ∃ x ∈ Y, dist x 0 < 18 := by
  obtain ⟨n,_,he⟩ := (h.final.near (1/4) (by norm_num)).exists
  obtain ⟨p,hp,hn⟩ := (h.fail n).witness
  have hm : p ∈ suppIn (high j u n) ((↑(22:ℕ):ℤ)*R n) :=
    supp_mono _ (by omega : 10*(R n:ℤ) ≤ (↑(22:ℕ):ℤ)*R n)
      (Finset.mem_filter.mpr ⟨hp,hn⟩)
  obtain ⟨x,hx,hd⟩ := he p hm
  have hb := scaled_dist_bound (a:=10) (h.pos n) (p:=p) (by simpa using hp)
  exact ⟨x,hx,by linarith [dist_triangle_left x 0 (scaled (R n) p)]⟩

theorem Pair.finite (h : Pair A R j u X Y) (G : External.Extension) (W : External.Wang) :
    Slices.H 2 X < ⊤ := by
  apply InnerLimit.finite G W (A:=(A:ℝ)) _ h.original.compact (by positivity)
  refine ⟨23,1,R,fun n => 26*R n,u,by norm_num,h.scale,?_,?_,?_⟩
  · simpa using h.original.bound
  · apply Eventually.of_forall
    intro n
    refine ⟨by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (R n)],
      h.thin_zero.2.1 n,?_⟩
    exact_mod_cast (Finset.card_le_card (supp_mono (u n)
      (show 26*(R n:ℤ) ≤ 30*R n by omega))).trans (h.fail n).budget
  · intro x hx δ hd
    filter_upwards [h.original.near δ hd] with n hn
    obtain ⟨p,hp,hh⟩ := hn.1 x hx
    exact ⟨p,(Finset.mem_filter.mp hp).2,by rwa [dist_comm]⟩

end Sparse3D.Blowup
