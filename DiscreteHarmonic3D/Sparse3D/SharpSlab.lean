import Sparse3D.Mixed
import Sparse3D.Narrow

/-! The sharp one-layer-per-step version of vertical elimination.
Both horizontal shift pairs lose one extreme offset at each step. -/
namespace Sparse3D
open Finset
noncomputable section

def east (u : Field) : Field :=
  fun p => u (p.1+1,p.2.1,p.2.2) + u (p.1,p.2.1-1,p.2.2)
def west (u : Field) : Field :=
  fun p => u (p.1-1,p.2.1,p.2.2) + u (p.1,p.2.1+1,p.2.2)

theorem HarmonicIn.east {r : ℤ} {u : Field} (h : HarmonicIn r u) :
    HarmonicIn (r-1) (Sparse3D.east u) := by
  intro x y z hp
  unfold InBox at hp
  have hx := h (x+1) y z (by unfold InBox; omega)
  have hy := h x (y-1) z (by unfold InBox; omega)
  simp only [HarmonicAt,adjacency,Sparse3D.east,add_sub_cancel_right,sub_add_cancel] at *
  linear_combination hx + hy

theorem HarmonicIn.west {r : ℤ} {u : Field} (h : HarmonicIn r u) :
    HarmonicIn (r-1) (Sparse3D.west u) := by
  intro x y z hp
  unfold InBox at hp
  have hx := h (x-1) y z (by unfold InBox; omega)
  have hy := h x (y+1) z (by unfold InBox; omega)
  simp only [HarmonicAt,adjacency,Sparse3D.west,add_sub_cancel_right,sub_add_cancel] at *
  linear_combination hx + hy

theorem StackIn.east {r : ℤ} {S : Finset ℤ} {u : Field} (hs : StackIn r u S)
    (hh : HarmonicIn r u) (hne : S.Nonempty) :
    StackIn (r-1) (Sparse3D.east u) ((S.erase (S.min' hne)).image (·-1)) := by
  intro x y z hp hn
  unfold InBox at hp
  have hm : x-y+1 ∈ S := by
    by_cases h : u (x+1,y,z) = 0
    · have h' : u (x,y-1,z) ≠ 0 := fun hz => hn (by simp [Sparse3D.east,h,hz])
      rw [show x-y+1=x-(y-1) by omega]
      exact hs _ _ _ (by unfold InBox; omega) h'
    · rw [show x-y+1=x+1-y by omega]
      exact hs _ _ _ (by unfold InBox; omega) h
  refine mem_image.mpr ⟨x-y+1,mem_erase.mpr ⟨?_,hm⟩,by omega⟩
  intro he
  have hz : ∀ i j k, InBox r i j k → i-j < x-y+1 → u (i,j,k) = 0 := by
    intro i j k hq hlt
    by_contra h
    exact (not_le.mpr hlt) (he ▸ min'_le S _ (hs _ _ _ hq h))
  have h := hh x y z (by unfold InBox; omega)
  apply hn
  simp only [HarmonicAt,adjacency,Sparse3D.east] at h ⊢
  rw [hz x y z (by unfold InBox; omega) (by omega),
    hz (x-1) y z (by unfold InBox; omega) (by omega),
    hz x (y+1) z (by unfold InBox; omega) (by omega),
    hz x y (z+1) (by unfold InBox; omega) (by omega),
    hz x y (z-1) (by unfold InBox; omega) (by omega)] at h
  linear_combination h

theorem StackIn.west {r : ℤ} {S : Finset ℤ} {u : Field} (hs : StackIn r u S)
    (hh : HarmonicIn r u) (hne : S.Nonempty) :
    StackIn (r-1) (Sparse3D.west u) ((S.erase (S.max' hne)).image (·+1)) := by
  intro x y z hp hn
  unfold InBox at hp
  have hm : x-y-1 ∈ S := by
    by_cases h : u (x-1,y,z) = 0
    · have h' : u (x,y+1,z) ≠ 0 := fun hz => hn (by simp [Sparse3D.west,h,hz])
      rw [show x-y-1=x-(y+1) by omega]
      exact hs _ _ _ (by unfold InBox; omega) h'
    · rw [show x-y-1=x-1-y by omega]
      exact hs _ _ _ (by unfold InBox; omega) h
  refine mem_image.mpr ⟨x-y-1,mem_erase.mpr ⟨?_,hm⟩,by omega⟩
  intro he
  have hz : ∀ i j k, InBox r i j k → x-y-1 < i-j → u (i,j,k) = 0 := by
    intro i j k hq hlt
    by_contra h
    exact (not_le.mpr hlt) (he ▸ le_max' S _ (hs _ _ _ hq h))
  have h := hh x y z (by unfold InBox; omega)
  apply hn
  simp only [HarmonicAt,adjacency,Sparse3D.west] at h ⊢
  rw [hz x y z (by unfold InBox; omega) (by omega),
    hz (x+1) y z (by unfold InBox; omega) (by omega),
    hz x (y-1) z (by unfold InBox; omega) (by omega),
    hz x y (z+1) (by unfold InBox; omega) (by omega),
    hz x y (z-1) (by unfold InBox; omega) (by omega)] at h
  linear_combination h

theorem vertical_sharp {u : Field} {S : Finset ℤ} {r : ℤ} (k : ℕ)
    (hk : S.card ≤ k) (hh : HarmonicIn r u) (hs : StackIn r u S) :
    VanishIn (r-k) (B^[k] u) := by
  induction k generalizing r u S with
  | zero =>
    intro x y z hp
    simp only [Function.iterate_zero_apply]
    by_contra h
    exact (card_pos.mpr ⟨_,hs _ _ _ (by simpa using hp) h⟩).not_ge hk
  | succ k ih =>
    by_cases hn : S.Nonempty
    · have h₁ := ih (card_image_le.trans (show (S.erase (S.min' hn)).card ≤ k by
        have := card_erase_add_one (S.min'_mem hn); omega)) hh.east (hs.east hh hn)
      have h₂ := ih (card_image_le.trans (show (S.erase (S.max' hn)).card ≤ k by
        have := card_erase_add_one (S.max'_mem hn); omega)) hh.west (hs.west hh hn)
      have h₃ : VanishIn r (B u + (east u + west u)) := by
        intro x y z hp
        have h := hh _ _ _ hp
        simp only [HarmonicAt,adjacency,Pi.add_apply,B,east,west] at *
        linear_combination h
      have h₄ := h₃.vertical k
      rw [iter_add B B_add,iter_add B B_add] at h₄
      rw [Function.iterate_succ_apply]
      intro x y z hp
      unfold InBox at hp
      have he := h₄ x y z (by unfold InBox; omega)
      rw [Pi.add_apply,Pi.add_apply,h₁ _ _ _ (by unfold InBox; omega),
        h₂ _ _ _ (by unfold InBox; omega),add_zero,add_zero] at he
      exact he
    · have hz : VanishIn r u := by
        intro x y z hp
        by_contra h
        exact hn ⟨_,hs _ _ _ hp h⟩
      exact hz.vertical _

theorem optimal_slab_lift {r : ℤ} {u : Field} {S : Finset ℤ}
    (hh : HarmonicIn r u) (hs : StackIn r u S) :
    VanishIn (r-S.card) (B^[S.card] u) ∧
    VanishIn (r-2*S.card) (F^[S.card] u) :=
  ⟨vertical_sharp S.card le_rfl hh hs,stack_F hh hs⟩

end
end Sparse3D
