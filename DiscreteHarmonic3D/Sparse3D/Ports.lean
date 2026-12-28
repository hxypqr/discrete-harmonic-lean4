import Sparse3D.Gain

/-! Directed exit in a Hausdorff limit via clopen neighborhoods of
a connected component. No limiting parameterization of paths is needed. -/
noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling

variable {X : Set E} {R : ℕ → ℕ} {a : ℕ} {u : ℕ → Field}
    {x : E} {f : E → ℝ} {K c : ℝ}

/-- A closed set meeting every clopen neighbourhood of the base point
in a compact metric space meets its connected component. -/
lemma component_hit {α : Type*} [TopologicalSpace α] [T2Space α] [CompactSpace α]
    (x : α) (T : Set α) (ht : IsClosed T)
    (hu : ∀ U : Set α, IsClopen U → x ∈ U → (U ∩ T).Nonempty) :
    ∃ y ∈ connectedComponent x, y ∈ T := by
  let I := {U : Set α // IsClopen U ∧ x ∈ U}
  let U : I → Set α := fun V => V.val ∩ T
  haveI : Nonempty I := ⟨⟨Set.univ,isClopen_univ,Set.mem_univ _⟩⟩
  have hd : Directed (· ⊇ ·) U := by
    intro V W
    refine ⟨⟨V.val ∩ W.val,V.property.1.inter W.property.1,V.property.2,W.property.2⟩,
      fun y hy => ⟨hy.1.1,hy.2⟩,fun y hy => ⟨hy.1.2,hy.2⟩⟩
  have hc (V : I) : IsClosed (U V) := V.property.1.isClosed.inter ht
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed U hd
    (fun V => hu V.val V.property.1 V.property.2) (fun V => (hc V).isCompact) hc
  rw [connectedComponent_eq_iInter_isClopen]
  exact ⟨y,Set.mem_iInter.mpr fun V => (Set.mem_iInter.mp hy V).1,
    (Set.mem_iInter.mp hy ⟨Set.univ,isClopen_univ,Set.mem_univ _⟩).2⟩

theorem oriented_exit (ha : 22 ≤ a) (ht : Thin R u) (hl : Limit R u a X)
    (hx : x ∈ window X) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4)
    (hf : ∀ z, Gain z f K c) (hcont : Continuous f) :
    ∃ y ∈ connectedComponentIn (X ∩ closedBall x (2*r)) x,
      dist y x = 2*r ∧ f x ≤ f y := by
  let A := X ∩ closedBall x (2*r)
  have hc : IsCompact A := hl.compact.inter_right isClosed_closedBall
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp hc
  have hax : x ∈ A := ⟨hx.2,mem_closedBall.mpr (by simp;positivity)⟩
  let x' : A := ⟨x,hax⟩
  let T : Set A := {y | dist y.val x = 2*r ∧ f x ≤ f y.val}
  have ht' : IsClosed T :=
    (isClosed_eq (continuous_subtype_val.dist continuous_const) continuous_const).inter
      (isClosed_le continuous_const (hcont.comp continuous_subtype_val))
  suffices ∃ y ∈ connectedComponent x', y ∈ T by
    obtain ⟨y,hy,hy'⟩ := this
    rw [connectedComponentIn_eq_image hax]
    exact ⟨y.val,⟨y,hy,rfl⟩,hy'⟩
  apply component_hit x' T ht'
  intro U hu hux
  obtain ⟨y,hy,hm⟩ := hu.isClosed.isCompact.exists_isMaxOn ⟨x',hux⟩
    (hcont.comp continuous_subtype_val).continuousOn
  refine ⟨y,hy,?_,hm hux⟩
  have hy' := mem_closedBall.mp y.property.2
  by_contra h
  have hyy := lt_of_le_of_ne hy' h
  obtain ⟨δ,hδ,hu'⟩ := Metric.isOpen_iff.mp hu.isOpen y hy
  let t := min 1 (min δ (2*r - dist y.val x))
  have ht₀ : 0 < t := by unfold t; exact lt_min zero_lt_one (lt_min hδ (by linarith))
  have hx' := mem_ball.mp hx.1
  obtain ⟨z,hz,hd,hf'⟩ := (hf y.val).limit ha ht hl y.property.1
    (by linarith [dist_triangle y.val x 0]) ht₀ (min_le_left _ _)
  · have hδ' : t ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    have hm' : t ≤ 2*r - dist y.val x := (min_le_right _ _).trans (min_le_right _ _)
    have hz' : z ∈ A := ⟨hz,mem_closedBall.mpr (by linarith [dist_triangle z y.val x])⟩
    have hv : (⟨z,hz'⟩ : A) ∈ U := hu' (mem_ball.mpr (hd.trans_le hδ'))
    have hi : f z ≤ f y.val := hm hv
    linarith [mul_pos (hf y.val).rate ht₀]

def potential (s : ℤ) (i : Fin 3) (x y : E) := s * y i - (3/5) * dist y x

lemma step_scaled {i : Fin 3} {s : ℤ} {q : Lattice} {R k : ℕ} (hr : 0 < R)
    (hl : (k:ℤ) ≤ s * entry q i) (hw : taxicab q ≤ 2 * (s * entry q i)) :
    (k:ℝ)/R ≤ s * scaled R q i ∧ taxi (scaled R q) ≤ 2 * (s * scaled R q i) := by
  have hp : (0:ℝ) < R := by exact_mod_cast hr
  rw [entry_scaled, taxi_scaled,← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hl) hp.le,
    div_le_div_of_nonneg_right (by
      have hh := (Int.cast_le (R:=ℝ)).mpr hw
      push_cast at hh
      exact hh) hp.le⟩

theorem potential_gain {s : ℤ} (hs : s = 1 ∨ s = -1) (i : Fin 3) (x z : E) :
    Gain z (potential s i x) 2 (1/10) := by
  have hl : Lip (potential s i x) 2 := by
    intro y w
    have he := abs_le.mp (coord y w i)
    have h := abs_le.mp (abs_dist_sub_le y w x)
    rcases hs with rfl|rfl <;> unfold potential <;> push_cast <;> rw [abs_le] <;>
      constructor <;> linarith [dist_nonneg (x:=y) (y:=w)]
  refine ⟨hl,by norm_num,by norm_num,?_⟩
  intro v R k p hr hp hk hh hn
  obtain ⟨q,hq,hv,h₁,_,h₂⟩ := directed_walk (k:=k) (hh.mono (by omega :
    21*(R:ℤ)+2*k ≤ 26*R)) hp hn i hs
  obtain ⟨h₃,h₄⟩ := step_scaled hr h₁ h₂
  have hd := cone_norm (s:=(s:ℝ)) (i:=i) (by exact_mod_cast hs) h₄
  have hm := (abs_le.mp (hl (scaled R p) z)).1
  refine ⟨q,hq,hv,?_⟩
  have ht := dist_triangle (scaled R (p+q)) (scaled R p) x
  have he : dist (scaled R (p+q)) (scaled R p) = ‖scaled R q‖ := by
    rw [scaled_add,dist_eq_norm,add_sub_cancel_left]
  rw [he] at ht
  rw [scaled_add] at ht ⊢
  unfold potential at *
  rw [PiLp.add_apply]
  linarith

theorem directed_ports : PortInput := by
  intro R u a X ha _ ht hl x hx r hr hr' i
  have h (s : ℤ) (hs : s = 1 ∨ s = -1) :=
    oriented_exit ha ht hl hx hr hr' (potential_gain hs i x)
      (by unfold potential; fun_prop)
  obtain ⟨p,hp,hd,he⟩ := h (-1) (Or.inr rfl)
  obtain ⟨q,hq,hd',he'⟩ := h 1 (Or.inl rfl)
  refine ⟨connectedComponentIn (X ∩ closedBall x (2*r)) x,fun y hy =>
    (connectedComponentIn_subset _ _ hy).1,isPreconnected_connectedComponentIn,
    fun y hy => mem_closedBall.mp (connectedComponentIn_subset _ _ hy).2,
    p,hp,q,hq,?_⟩
  simp only [potential, dist_self, Int.cast_neg, Int.cast_one] at he he'
  constructor <;> linarith

end Sparse3D.Blowup
