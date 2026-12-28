import Sparse3D.Ports

/-! Failure of section escape produces a separated piece of the slice.
A uniform collar persists on all nearby slices of the compact limit. -/
noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling


variable {X : Set E} {p : E} {i : Fin 3}

structure Collar (X : Set E) (i : Fin 3) (p : E) (K : Set E) (δ η : ℝ) : Prop where
  center : p ∈ K
  width : 0 < δ
  depth : 0 < η
  small : thickening δ K ⊆ Metric.ball p (1/4)
  gap : ∀ y ∈ X, |y i - p i| < η → y ∈ thickening (δ/2) K → y ∈ thickening (δ/8) K

lemma collar_exists (hc : IsCompact X) (hp : p ∈ X)
    (hn : ¬∃ A ⊆ Slices.slice i X (p i), IsPreconnected A ∧ p ∈ A ∧
      ∃ b ∈ A, 1/4 ≤ dist b p) :
    ∃ K δ η, Collar X i p K δ η := by
  let A := Slices.slice i X (p i) ∩ closedBall p (1/4)
  have hc' : IsCompact A :=
    (hc.inter_right (isClosed_eq (by fun_prop) continuous_const)).inter_right isClosed_closedBall
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp hc'
  have hp' : p ∈ A := ⟨⟨hp,rfl⟩,mem_closedBall.mpr (by simp)⟩
  let p' : A := ⟨p,hp'⟩
  let T := {y : A | 1/4 ≤ dist y.val p}
  have ht : IsClosed T := isClosed_le continuous_const
    (continuous_subtype_val.dist continuous_const)
  have hm : ¬∀ U : Set A, IsClopen U → p' ∈ U → (U ∩ T).Nonempty := by
    intro h
    obtain ⟨y,hy,hy'⟩ := component_hit p' T ht h
    apply hn
    refine ⟨connectedComponentIn A p,fun z hz => (connectedComponentIn_subset _ _ hz).1,
      isPreconnected_connectedComponentIn,mem_connectedComponentIn hp',y.val,?_,hy'⟩
    rw [connectedComponentIn_eq_image hp']
    exact ⟨y,hy,rfl⟩
  obtain ⟨U,hU⟩ := not_forall.mp hm
  obtain ⟨hu,hU⟩ := Classical.not_imp.mp hU
  obtain ⟨hpU,htU⟩ := Classical.not_imp.mp hU
  let K := Subtype.val '' U
  let J := Subtype.val '' Uᶜ
  have hK : IsCompact K := hu.isClosed.isCompact.image continuous_subtype_val
  have hJ : IsCompact J := hu.isOpen.isClosed_compl.isCompact.image continuous_subtype_val
  have ho : K ⊆ Metric.ball p (1/4) ∩ Jᶜ := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨mem_ball.mpr (lt_of_not_ge fun h => ?_),?_⟩
    · have hz : (U ∩ T).Nonempty := ⟨y,hy,h⟩
      exact htU hz
    · rintro ⟨z,hz,hzy⟩
      exact hz ((Subtype.ext hzy : z = y).symm ▸ hy)
  obtain ⟨δ,hδ,he⟩ := hK.exists_thickening_subset_open
    (isOpen_ball.inter hJ.isClosed.isOpen_compl) ho
  have hsmall := Set.Subset.trans he Set.inter_subset_left
  let B := X ∩ (cthickening (δ/2) K ∩ (thickening (δ/8) K)ᶜ)
  have hB : IsCompact B := hc.inter_right
    (isClosed_cthickening.inter isOpen_thickening.isClosed_compl)
  have hnz (y : E) (hy : y ∈ B) : 0 < |y i - p i| := by
    apply abs_pos.mpr
    intro h
    have hy' := he (cthickening_subset_thickening' hδ (by linarith : δ/2 < δ) K hy.2.1)
    have ha : y ∈ A := ⟨⟨hy.1,sub_eq_zero.mp h⟩,ball_subset_closedBall hy'.1⟩
    have hu' : (⟨y,ha⟩ : A) ∈ U :=
      Classical.byContradiction fun h' => hy'.2 ⟨⟨y,ha⟩,h',rfl⟩
    exact hy.2.2 (mem_thickening_iff.mpr
      ⟨y,⟨⟨y,ha⟩,hu',rfl⟩,by rw [dist_self]; positivity⟩)
  obtain ⟨η,hη,hb⟩ : ∃ η : ℝ, 0 < η ∧ ∀ y ∈ B, η ≤ |y i - p i| := by
    by_cases hb : B.Nonempty
    · obtain ⟨z,hz,hmin⟩ := hB.exists_isMinOn hb
        (show Continuous (fun y : E => |y i - p i|) by fun_prop).continuousOn
      exact ⟨_,hnz z hz,fun _ hy => hmin hy⟩
    · exact ⟨1,zero_lt_one,fun y hy => False.elim (hb ⟨y,hy⟩)⟩
  refine ⟨K,δ,η,⟨p',hpU,rfl⟩,hδ,hη,hsmall,?_⟩
  intro y hy he' hy'
  by_contra h
  exact he'.not_ge (hb y ⟨hy,thickening_subset_cthickening _ _ hy',h⟩)

end Sparse3D.Blowup
