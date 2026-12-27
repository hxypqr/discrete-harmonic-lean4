import Sparse3D.Isolate
import Sparse3D.Rectangle

/-! Quantitative form of the narrow slab lemma, on the centered cube
in coordinates where the supporting forms are x-y. -/
namespace Sparse3D
open Finset
noncomputable section
open scoped Classical

def active (u : Field) (r : ℤ) : Finset ℤ :=
  (suppIn u r).image (fun p => p.1-p.2.1)

lemma active_iff {u : Field} {r d : ℤ} : d ∈ active u r ↔
    ∃ j z, InBox r (j+d) j z ∧ u (j+d,j,z) ≠ 0 := by
  rw [active,mem_image]
  constructor
  · rintro ⟨⟨x,y,z⟩,h,hx⟩
    change x-y=d at hx
    rw [show x = y+d by omega] at h
    exact ⟨y,z,mem_box.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  · rintro ⟨j,z,h,he⟩
    exact ⟨(j+d,j,z),mem_filter.mpr ⟨mem_box.mpr h,he⟩,by simp⟩

lemma active_stack (u : Field) (r : ℤ) : StackIn r u (active u r) := by
  intro x y z hp he
  exact mem_image.mpr ⟨(x,y,z),mem_filter.mpr ⟨mem_box.mpr hp,he⟩,rfl⟩

def Narrow (u : Field) (L b : ℤ) : Prop :=
  ∀ x y z, InBox L x y z → u (x,y,z) ≠ 0 → 128*|x-y-b| ≤ L

lemma active_small {b L : ℤ} {u : Field} (hs : Narrow u L b) (hl : 256 ≤ L) :
    32*((active u L).card : ℤ) ≤ L := by
  have h : active u L ⊆ Icc (b-L/128) (b+L/128) := by
    intro a ha
    obtain ⟨j,z,hp,hu⟩ := active_iff.mp ha
    have := hs _ _ _ hp hu
    rw [abs_eq_max_neg] at this
    rw [mem_Icc]
    omega
  have := card_le_card h
  rw [Int.card_Icc] at this
  omega

/-- Each active quarter-cube offset carries at least L²/4 sites in
the half-cube. The integer estimate avoids floor errors. -/
theorem narrow_density {L b d : ℤ} {u : Field} (hl : 256 ≤ L)
    (hh : HarmonicIn L u) (hs : Narrow u L b) (ha : d ∈ active u (L/4)) :
    L.toNat^2 ≤ 4 * (within u d (L/2)).card := by
  obtain ⟨j,z,hp,hn⟩ := active_iff.mp ha
  have hk := active_small hs hl
  have hv := slab_lift hh (active_stack u L)
  have h := rectangle_missing (r:=L/2) (j₀:=j) (z₀:=z) (d:=d)
    (by unfold InBox at *; omega) hn (hv.1.mono (by omega)) (hv.2.mono (by omega))
  let K := (active u L).card
  let W := (2*(L/2)+1).toNat
  let T := (2*(L/2)+1-|d|).toNat
  have hw : L.toNat ≤ W := by unfold W; omega
  have ht : L.toNat + 4*((K-1)+(2*K-1)) ≤ 4*T := by
    unfold T K
    unfold InBox at hp
    rw [abs_eq_max_neg]
    omega
  have hc := Nat.mul_le_mul_right W ht
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at hc
  have hs' := area_split u d (L/2)
  rw [plane_card] at hs'
  change (within u d (L/2)).card + (missing u d (L/2)).card = T * W at hs'
  change (missing u d (L/2)).card ≤ ((K-1)+(2*K-1)) * W at h
  rw [pow_two]
  exact (Nat.mul_le_mul_left _ hw).trans (by omega)

lemma within_le {u : Field} {r s d : ℤ} (hle : s ≤ r) :
    within u d s ⊆ suppIn u r := by
  rintro ⟨x,y,z⟩ h
  obtain ⟨hm,hn⟩ := mem_filter.mp h
  have hh := (mem_plane.mp hm).1
  exact mem_filter.mpr ⟨mem_box.mpr (by unfold InBox at *; omega),hn⟩

lemma planes_disjoint (u : Field) (r : ℤ) {a b : ℤ} (h : a ≠ b) :
    Disjoint (within u a r) (within u b r) := by
  rw [Finset.disjoint_left]
  rintro ⟨x,y,z⟩ h₁ h₂
  exact h (((mem_plane.mp (mem_filter.mp h₁).1).2).symm.trans
    ((mem_plane.mp (mem_filter.mp h₂).1).2))

theorem narrow_offsets {L b : ℤ} {u : Field} (hl : 256 ≤ L)
    (hh : HarmonicIn L u) (hs : Narrow u L b) :
    (active u (L/4)).card * L.toNat^2 ≤ 4*(suppIn u (L/2)).card := by
  let S := active u (L/4)
  let W := fun d => within u d (L/2)
  have h : S.biUnion W ⊆ suppIn u (L/2) := by
    intro p hp
    obtain ⟨d,_,hv⟩ := mem_biUnion.mp hp
    exact within_le le_rfl hv
  have hc := card_le_card h
  rw [card_biUnion (by
    intro i _ j _ hij
    exact planes_disjoint u _ hij)] at hc
  calc
    _ = ∑ _d ∈ S, L.toNat^2 := by simp [S]
    _ ≤ ∑ d ∈ S, 4*(W d).card :=
      sum_le_sum (fun d hd => narrow_density hl hh hs hd)
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hc

end
end Sparse3D
