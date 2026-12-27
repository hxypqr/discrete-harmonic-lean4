import Sparse3D.Seeds

namespace Sparse3D.ShiftCount
open Finset
open scoped Classical
noncomputable section

variable {H : ℕ}

def hits (T : Term H) (p : Lattice) (Y : Finset Lattice) :=
  (univ : Finset (Seed H)).filter fun a => landing T p a ∈ Y

def slice (Y : Finset Lattice) (e : Dir) (b : ℤ) :=
  Y.filter fun q => e.offset q = b

theorem single_bound {e : Dir} {T : Term H} (h : T.active = {e})
    (p : Lattice) (Y : Finset Lattice) :
    (hits T p Y).card ≤ (slice Y e (e.offset p)).card * H^10 := by
  have hs : ({(e,false),(e,true)} : Finset Slot).card=2 := by simp
  have hY (a) (ha : a ∈ hits T p Y) : landing T p a ∈ slice Y e (e.offset p) := by
    refine mem_filter.mpr ⟨(mem_filter.mp ha).2,?_⟩
    simp [landing,h,offset_add,offset_step]
  have hh := seed_bound (f:=landing T p) {(e,false),(e,true)}
    (fun _ _ => single_decode h) hY
  rwa [hs] at hh

theorem mixed_bound {e f : Dir} {T : Term H}
    (he : e ∈ T.active) (hf : f ∈ T.active) (hne : e ≠ f)
    (p : Lattice) (Y : Finset Lattice) :
    (hits T p Y).card ≤ Y.card * H^9 := by
  have hs : ({(e,false),(e,true),(f,false)} : Finset Slot).card=3 := by simp [hne]
  have hY (a) (ha : a ∈ hits T p Y) : landing T p a ∈ Y := (mem_filter.mp ha).2
  have hh := seed_bound (f:=landing T p) {(e,false),(e,true),(f,false)}
    (fun _ _ => mixed_decode he hf hne) hY
  rwa [hs] at hh

def Forces (p : Lattice) (Y : Finset Lattice) (B H : ℕ) : Prop :=
  ∃ T : Finset (Term H), T.card ≤ B ∧ ∀ a : Seed H, ∃ t ∈ T, landing t p a ∈ Y

theorem pigeonhole {p : Lattice} {Y : Finset Lattice} {B : ℕ}
    (h : Forces p Y B H) (hh : 0 < H) :
    ∃ t : Term H, H^12 ≤ B * (hits t p Y).card := by
  obtain ⟨T,hT,hcov⟩ := h
  let a₀ : Seed H := fun _ => ⟨0,hh⟩
  obtain ⟨t₀,ht₀,_⟩ := hcov a₀
  obtain ⟨t,_,hmax⟩ := exists_max_image T (fun t => (hits t p Y).card) ⟨t₀,ht₀⟩
  have hc : univ ⊆ T.biUnion (fun s => hits s p Y) := by
    intro a _
    obtain ⟨s,hs,he⟩ := hcov a
    exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have h' := (card_le_card hc).trans card_biUnion_le
  have hslot : Fintype.card Slot = 12 := by decide
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,hslot] at h'
  refine ⟨t,h'.trans ?_⟩
  have he := sum_le_sum (s:=T) (g:=fun _ => (hits t p Y).card) hmax
  rw [sum_const,smul_eq_mul] at he
  exact he.trans (Nat.mul_le_mul_right _ hT)

/-- Exact random-shift alternative. The support is cubic at the shift
scale, or one plane through the original site carries quadratic mass. -/
theorem cubic_or_plane {p : Lattice} {Y : Finset Lattice} {B : ℕ}
    (h : Forces p Y B H) (hh : 0 < H) :
    H^3 ≤ B*Y.card ∨ ∃ e : Dir, H^2 ≤ B*(slice Y e (e.offset p)).card := by
  obtain ⟨t,ht⟩ := pigeonhole h hh
  obtain ⟨e,he⟩ := t.nonempty
  by_cases hv : t.active = {e}
  · right
    refine ⟨e,?_⟩
    have hs := ht.trans (Nat.mul_le_mul_left B (single_bound hv p Y))
    rw [show (12:ℕ)=2+10 by decide,pow_add,← mul_assoc] at hs
    exact Nat.le_of_mul_le_mul_right hs (by positivity)
  · left
    have : ∃ f ∈ t.active, e ≠ f := by
      by_contra! h'
      apply hv
      ext f
      rw [mem_singleton]
      exact ⟨fun hf => (h' f hf).symm, fun hfe => hfe.symm ▸ he⟩
    obtain ⟨f,hf,hne⟩ := this
    have hs := ht.trans (Nat.mul_le_mul_left B (mixed_bound he hf hne p Y))
    rw [show (12:ℕ)=3+9 by decide,pow_add,← mul_assoc] at hs
    exact Nat.le_of_mul_le_mul_right hs (by positivity)

end
end Sparse3D.ShiftCount
