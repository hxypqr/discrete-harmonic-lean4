import Sparse3D.Basic

/-! A local version of the narrow slab lemma. Each application of the
tangential sum eliminates the lowest surviving offset. The recurrence
therefore requires no interpolation in an auxiliary spectral variable. -/
namespace Sparse3D
noncomputable section

def InBox (r x y z : ℤ) : Prop := -r ≤ x ∧ x ≤ r ∧ -r ≤ y ∧ y ≤ r ∧ -r ≤ z ∧ z ≤ r

def HarmonicIn (r : ℤ) (u : Field) : Prop :=
  ∀ x y z, InBox r x y z → HarmonicAt u (x,y,z)

def StackIn (r : ℤ) (u : Field) (S : Finset ℤ) : Prop :=
  ∀ x y z, InBox r x y z → u (x,y,z) ≠ 0 → x-y ∈ S

def VanishIn (r : ℤ) (u : Field) : Prop :=
  ∀ x y z, InBox r x y z → u (x,y,z) = 0

def F (u : Field) : Field :=
  fun p => u p + u (p.1+1,p.2.1+1,p.2.2)

def B (u : Field) : Field :=
  fun p => u (p.1,p.2.1,p.2.2+1) + u (p.1,p.2.1,p.2.2-1) - 6*u p

theorem HarmonicIn.F_apply {u : Field} {r : ℤ} (h : HarmonicIn r u) :
    HarmonicIn (r-1) (F u) := by
  intro x y z hx
  unfold InBox at hx
  have a := h x y z (by unfold InBox; omega)
  have b := h (x+1) (y+1) z (by unfold InBox; omega)
  simp only [HarmonicAt, adjacency, F, sub_add_cancel, add_sub_cancel_right] at *
  linear_combination a + b

theorem StackIn.peel {u : Field} {S : Finset ℤ} {r : ℤ}
    (hs : StackIn r u S) (hh : HarmonicIn r u) (hn : S.Nonempty) :
    StackIn (r-2) (F u) (S.erase (S.min' hn)) := by
  intro x y z hp hne
  unfold InBox at hp
  have hm : x-y ∈ S := by
    by_cases h : u (x,y,z) = 0
    · have h' : u (x+1,y+1,z) ≠ 0 := by
        intro he
        apply hne
        simp [F,h,he]
      simpa using hs _ _ _ (by unfold InBox; omega) h'
    · exact hs _ _ _ (by unfold InBox; omega) h
  refine Finset.mem_erase.mpr ⟨?_,hm⟩
  intro he
  have zero : ∀ a b c, InBox r a b c → a-b < x-y → u (a,b,c) = 0 := by
    intro a b c hbox hlt
    by_contra h
    exact (not_le.mpr hlt) (he ▸ Finset.min'_le S _ (hs _ _ _ hbox h))
  have h := hh x (y+1) z (by unfold InBox; omega)
  have z0 := zero x (y+1) z (by unfold InBox; omega) (by omega)
  have z1 := zero (x-1) (y+1) z (by unfold InBox; omega) (by omega)
  have z2 := zero x (y+1+1) z (by unfold InBox; omega) (by omega)
  have z3 := zero x (y+1) (z+1) (by unfold InBox; omega) (by omega)
  have z4 := zero x (y+1) (z-1) (by unfold InBox; omega) (by omega)
  apply hne
  simp only [HarmonicAt, adjacency,F,add_sub_cancel_right,z0,z1,z2,z3,z4] at *
  linear_combination h

theorem stack_F {S : Finset ℤ} {r : ℤ} {u : Field}
    (hh : HarmonicIn r u) (hs : StackIn r u S) :
    VanishIn (r-2*(S.card : ℤ)) (F^[S.card] u) := by
  induction S using Finset.strongInductionOn generalizing r u with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · let T := S.erase (S.min' hn)
      have hlt : T ⊂ S := Finset.erase_ssubset (S.min'_mem hn)
      have he : S.card = T.card + 1 := (Finset.card_erase_add_one (S.min'_mem hn)).symm
      have hm : HarmonicIn (r-2) (F u) := by
        intro x y z h
        exact hh.F_apply _ _ _ (by unfold InBox at *; omega)
      have a := ih T hlt hm (hs.peel hh hn)
      rw [he, Function.iterate_succ_apply,show r-2*((T.card+1:ℕ):ℤ) = r-2-2*(T.card:ℤ) by omega]
      exact a
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      subst S
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, Function.iterate_zero_apply]
      intro x y z h
      by_contra he
      exact Finset.notMem_empty _ (hs _ _ _ h he)

theorem FB (u : Field) : F (B u) = B (F u) := by
  ext ⟨x,y,z⟩
  simp only [F,B]
  ring

def H (u : Field) : Field := fun p => -(u (p.1-1,p.2.1,p.2.2)+u (p.1,p.2.1-1,p.2.2))

theorem HB (u : Field) : H (B u) = B (H u) := by
  ext ⟨x,y,z⟩
  simp only [H,B]
  ring

theorem BH {r : ℤ} {u : Field} (hh : HarmonicIn r u) (n : ℕ)
    {x y z : ℤ} (hp : InBox (r-n) x y z) :
    (B^[n] (B u)) (x,y,z) = H (B^[n] (F u)) (x,y,z) := by
  induction n generalizing z with
  | zero =>
    have h := hh x y z (by unfold InBox at *; omega)
    simp only [HarmonicAt,adjacency,Function.iterate_zero_apply,H,F,B,sub_add_cancel] at *
    linear_combination h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' B n (F u),HB]
    unfold InBox at hp
    simp only [B]
    rw [ih (z:=z+1) (by unfold InBox; omega), ih (z:=z-1) (by unfold InBox; omega),
      ih (z:=z) (by unfold InBox; omega)]

theorem B_of_F {r : ℤ} {u : Field} {n : ℕ}
    (hh : HarmonicIn r u) (h : VanishIn (r-2*(n:ℤ)) (F^[n] u)) :
    VanishIn (r-3*(n:ℤ)) (B^[n] u) := by
  induction n generalizing r u with
  | zero => simpa using h
  | succ n ih =>
    have h' : VanishIn (r-2-2*(n:ℤ)) (F^[n] (F u)) := by
      rw [Function.iterate_succ_apply] at h
      rwa [show r-2-2*(n:ℤ) = r-2*((n+1:ℕ):ℤ) by omega]
    have hm : HarmonicIn (r-2) (F u) := by
      intro x y z hp
      exact hh.F_apply _ _ _ (by unfold InBox at *; omega)
    have hz := ih hm h'
    intro x y z hp
    unfold InBox at hp
    rw [Function.iterate_succ_apply,BH hh n (by unfold InBox; omega)]
    simp only [H]
    rw [hz _ _ _ (by unfold InBox; omega),hz _ _ _ (by unfold InBox; omega)]
    simp

theorem slab_lift {S : Finset ℤ} {r : ℤ} {u : Field}
    (hh : HarmonicIn r u) (hs : StackIn r u S) :
    VanishIn (r-2*(S.card:ℤ)) (F^[S.card] u) ∧
    VanishIn (r-3*(S.card:ℤ)) (B^[S.card] u) :=
  ⟨stack_F hh hs, B_of_F hh (stack_F hh hs)⟩

end
end Sparse3D
