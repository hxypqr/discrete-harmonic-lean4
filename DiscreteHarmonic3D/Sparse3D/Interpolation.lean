import Sparse3D.Cancellation

/-! Finite interpolation for one orientation. The vanishing of the
ordinary mixed factors on a buffered cube supplies universal weights,
without polynomial division in a ring of translation operators. -/
namespace Sparse3D.ShiftCount
open Finset Tiling
open scoped Classical
noncomputable section

variable {M H : ℕ}

/-- Linear interpolation from a finite family of sample values. -/
theorem interpolation {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (E : V →ₗ[ℂ] (ι → ℂ)) (f : V →ₗ[ℂ] ℂ)
    (h : ∀ v, E v = 0 → f v = 0) :
    ∃ w : ι → ℂ, ∀ v, f v + ∑ i, w i * E v i = 0 := by
  have hs : Function.Surjective E.rangeRestrict := by
    rintro ⟨y,x,hx⟩
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨s,hs'⟩ := E.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  obtain ⟨g,hg⟩ := (f.comp s).exists_extend
  refine ⟨fun i => -g (Pi.basisFun ℂ ι i),fun v => ?_⟩
  have he : E (s (E.rangeRestrict v)) = E v :=
    congrArg Subtype.val (DFunLike.congr_fun hs' (E.rangeRestrict v))
  have h₁ := h (s (E.rangeRestrict v)-v) (by rw [map_sub,he,sub_self])
  rw [map_sub,sub_eq_zero] at h₁
  have h₂ : g (E v) = f v := (DFunLike.congr_fun hg (E.rangeRestrict v)).trans h₁
  have h₃ := congrArg g ((Pi.basisFun ℂ ι).sum_repr (E v))
  simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,h₂] at h₃
  simp only [neg_mul,sum_neg_distrib,add_neg_eq_zero]
  exact h₃.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)

def tangent : Field →ₗ[ℂ] Field where
  toFun := F
  map_add' := by intros; funext p; simp only [F,Pi.add_apply]; ring
  map_smul' := by intros; funext p; simp only [F,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring

def vertical : Field →ₗ[ℂ] Field where
  toFun := B
  map_add' := by intros; funext p; simp only [B,Pi.add_apply]; ring
  map_smul' := by intros; funext p; simp only [B,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]; ring

def tests (T : Field →ₗ[ℂ] Field) (M : ℕ) (r : ℤ) : Submodule ℂ Field where
  carrier := {v | VanishIn r (T^[M] v)}
  zero_mem' := by
    have h : T^[M] 0 = 0 := Function.iterate_fixed (map_zero T) _
    change VanishIn r (T^[M] 0)
    rw [h]
    intro _ _ _ _
    rfl
  add_mem' := by
    intro u v hu hv
    change VanishIn r (T^[M] u) at hu
    change VanishIn r (T^[M] v) at hv
    have he : T^[M] (u+v) = T^[M] u + T^[M] v := by
      clear hu hv
      induction M with
      | zero => rfl
      | succ k ih =>
        simp only [Function.iterate_succ_apply', ih, map_add]
    change VanishIn r (T^[M] (u+v))
    rw [he]
    intro x y z hp
    simp only [Pi.add_apply,hu x y z hp,hv x y z hp,add_zero]
  smul_mem' := by
    intro c v hv
    change VanishIn r (T^[M] v) at hv
    have he : T^[M] (c • v) = c • T^[M] v := by
      clear hv
      induction M with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply', ih, map_smul]
    change VanishIn r (T^[M] (c • v))
    rw [he]
    intro x y z hp
    simp only [Pi.smul_apply,hv x y z hp,smul_zero]

def atStep (s : ℤ) {m : ℕ} (k : Fin m) := (k.val+1:ℤ)*s

lemma steps {m : ℕ} {s r : ℤ} (hs : 0 < s) (hr : (m:ℤ)*s ≤ r) :
    ((univ : Finset (Fin m)).image (atStep s)).card = m ∧
      ∀ z ∈ (univ : Finset (Fin m)).image (atStep s), 0 ≤ z ∧ z ≤ r := by
  have h : Function.Injective (atStep s (m:=m)) := by
    intro i j he
    exact Fin.ext (by have := mul_right_cancel₀ hs.ne' (show (i.val+1:ℤ)*s = (j.val+1:ℤ)*s from he); omega)
  refine ⟨by rw [card_image_of_injective _ h,card_univ,Fintype.card_fin],?_⟩
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  unfold atStep
  exact ⟨by positivity,(mul_le_mul_of_nonneg_right (by omega) hs.le).trans hr⟩

def sample (M : ℕ) (s t : ℤ) (i : Choice M) : Lattice :=
  (atStep s i.1, atStep s i.1, atStep t i.2)

theorem unisolvent {r s t : ℤ} {u : Field} (hr : 0 ≤ r)
    (hs : 0 < s) (ht : 0 < t) (h₁ : (M:ℤ)*s ≤ r) (h₂ : 2*(M:ℤ)*t ≤ r)
    (hf : VanishIn r (F^[M] u)) (hb : VanishIn r (B^[M] u))
    (hu : ∀ i, u (sample M s t i) = 0) : u (0,0,0) = 0 := by
  obtain ⟨c₁,b₁⟩ := steps (m:=M) hs h₁
  obtain ⟨c₂,b₂⟩ := steps (m:=2*M) ht (r:=r) (by push_cast;exact h₂)
  by_contra hn
  have hlt := Lines.column_zeros (a:=0) (b:=r) (k:=M) le_rfl hr hn
    (fun z hz hz' => hb _ _ _ (by unfold InBox;omega)) ((univ : Finset (Fin (2*M))).image (atStep t)) (by
      intro z hz
      obtain ⟨hlo,hhi⟩ := b₂ z hz
      refine ⟨hlo,hhi,?_⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      by_contra hn'
      have hn'' : u (0+0,0,atStep t j) ≠ 0 := by simpa using hn'
      have hx := Lines.row_zeros (a:=0) (b:=r) (k:=M) le_rfl hr hn''
        (fun x hx hx' => hf _ _ _ (by unfold InBox;omega)) ((univ : Finset (Fin M)).image (atStep s)) (by
          intro x hx
          obtain ⟨h₃,h₄⟩ := b₁ x hx
          obtain ⟨i,_,rfl⟩ := mem_image.mp hx
          exact ⟨h₃,h₄,by rw [add_zero];exact hu (i,j)⟩)
      exact (lt_irrefl M) (c₁.symm.trans_lt hx))
  exact (lt_irrefl (2*M)) (c₂.symm.trans_lt hlt)

theorem stencil {r s t : ℤ} (hr : 0 ≤ r) (hs : 0 < s) (ht : 0 < t)
    (h₁ : (M:ℤ)*s ≤ r) (h₂ : 2*(M:ℤ)*t ≤ r) :
    ∃ w : Choice M → ℂ, ∀ u : Field, VanishIn r (F^[M] u) → VanishIn r (B^[M] u) →
      u (0,0,0) + ∑ i, w i * u (sample M s t i) = 0 := by
  let V := tests tangent M r ⊓ tests vertical M r
  let E : V →ₗ[ℂ] (Choice M → ℂ) :=
    { toFun := fun u i => u.val (sample M s t i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : V →ₗ[ℂ] ℂ :=
    { toFun := fun u => u.val (0,0,0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨w,hw⟩ := interpolation E f (fun v hv =>
    unisolvent hr hs ht h₁ h₂ v.property.1 v.property.2 (congrFun hv))
  exact ⟨w,fun u h g => hw ⟨u,h,g⟩⟩

end
end Sparse3D.ShiftCount
