import Sparse3D.Missing
import Sparse3D.CharacteristicPlane
import Sparse3D.Narrow

/-! Exact extremizer among a single characteristic plane, and an
upper bound for the unrestricted minimum. -/
namespace Sparse3D
open Finset
noncomputable section

def normalized (u : Field) : Prop := Harmonic u ∧ u (0,0,0) ≠ 0

def counts (N : ℕ) := {m : ℕ | ∃ u, normalized u ∧ (suppIn u N).card = m}

def m3 (N : ℕ) : ℕ := sInf (counts N)

def model : Field := characteristicPlaneMode 0 characteristicRoot⁻¹ (-characteristicRoot)

theorem model_normalized : normalized model := by
  refine ⟨characteristicPlaneMode_harmonic _ _ _,?_⟩
  have h := sub_ne_zero.mpr (Ne.symm characteristicRoot_distinct)
  simpa [model,characteristicPlaneMode,planeExtension,sub_eq_add_neg] using h

theorem model_zero (n : ℤ) : model (n,n,1) = 0 := by
  simp [model,characteristicPlaneMode,planeExtension,characteristicRoot_ne_zero]

theorem Harmonic.in_box {u : Field} (hu : Harmonic u) (r : ℤ) :
    HarmonicIn r u := fun x y z _ => hu (x,y,z)

lemma normalized_single_plane_lower (N : ℕ) {u : Field} (h : normalized u)
    (hs : SupportedOnPlane u 0) :
    (2*N+1)*(2*N) ≤ (suppIn u N).card := by
  have hc : covered [] 0 (N+6) u := by
    intro x y z _ hn
    left
    by_contra h
    exact hn (hs x y z h)
  have hh := isolated_count (J:=N) (j:=0) (z:=0) (h.1.in_box _) hc
    (by simp) (by unfold InBox; omega) h.2 (by simp)
  have eq : (2*(N:ℤ)+1).toNat = 2*N+1 := by omega
  simp only [abs_zero,sub_zero,eq,List.length_nil,mul_zero,zero_add,one_mul] at hh
  have hw : (within u 0 N).card ≤ (suppIn u N).card := card_le_card (within_le le_rfl)
  rw [Nat.mul_add,Nat.mul_one] at hh
  omega

theorem model_card (N : ℕ) (hN : 1 ≤ N) :
    (suppIn model N).card = (2*N+1)*(2*N) := by
  have hs : SupportedOnPlane model 0 := characteristicPlaneMode_supported _ _ _
  apply Nat.le_antisymm _ (normalized_single_plane_lower N model_normalized hs)
  have inc : suppIn model N ⊆ within model 0 N := by
    rintro ⟨x,y,z⟩ hp
    obtain ⟨hm,hn⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_plane.mpr ⟨mem_box.mp hm,?_⟩,hn⟩
    by_contra h
    exact hn (hs x y z h)
  let row : ℤ → Lattice := fun n => (n,n,1)
  have im : (grids N).image row ⊆ missing model 0 N := by
    intro p hp
    obtain ⟨n,h,rfl⟩ := mem_image.mp hp
    have ⟨hn,hN'⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_plane.mpr ⟨by unfold InBox; omega,sub_self _⟩,model_zero n⟩
  have hm := card_le_card im
  have hi : Function.Injective row := fun a b h => congrArg Prod.fst h
  rw [card_image_of_injective _ hi,grid_card] at hm
  have ha := area_split model 0 N
  rw [plane_card,abs_zero,sub_zero] at ha
  have eq : (2*(N:ℤ)+1).toNat = 2*N+1 := by omega
  rw [eq,Nat.mul_add,Nat.mul_one] at ha
  rw [eq] at hm
  exact (card_le_card inc).trans (by omega)

theorem m3_upper (N : ℕ) (hN : 1 ≤ N) : m3 N ≤ (2*N+1)*(2*N) := by
  apply Nat.sInf_le
  exact ⟨model,model_normalized,model_card N hN⟩

theorem m3_attained (N : ℕ) :
    ∃ u, normalized u ∧ (suppIn u N).card = m3 N :=
  Nat.sInf_mem (s:=counts N) ⟨_,model,model_normalized,rfl⟩

end
end Sparse3D
