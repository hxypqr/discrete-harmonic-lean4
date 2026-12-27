import Sparse3D.Shift

namespace Sparse3D.ShiftCount
open Finset
open scoped Classical
noncomputable section

def heavy (Y : Finset Lattice) (B H : ℕ) (e : Dir) :=
  (Y.image e.offset).filter fun b => H^2 ≤ B*(slice Y e b).card

def planes (Y : Finset Lattice) (B H : ℕ) : Finset Plane :=
  univ.biUnion (fun e : Dir => (heavy Y B H e).image (fun b => (e,b)))

lemma heavy_card (Y : Finset Lattice) (B H : ℕ) (e : Dir) :
    (heavy Y B H e).card * H^2 ≤ B*Y.card := by
  let S := heavy Y B H e
  have hd : Set.PairwiseDisjoint (↑S : Set ℤ) (slice Y e) := by
    intro b _ c _ h
    apply disjoint_left.mpr
    intro p hb hc
    exact h ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hc).2)
  have hs : S.biUnion (slice Y e) ⊆ Y := by
    intro p hp
    obtain ⟨b,_,he⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp he).1
  have hc := card_le_card hs
  rw [card_biUnion hd] at hc
  have ha := sum_le_sum (s:=S) (f:=fun _ => H^2) (g:=fun b => B*(slice Y e b).card)
    (fun b hb => (mem_filter.mp hb).2)
  rw [sum_const,smul_eq_mul,← mul_sum] at ha
  exact ha.trans (Nat.mul_le_mul_left _ hc)

lemma heavy_mem {p : Lattice} {Y : Finset Lattice} {H B : ℕ} {e : Dir}
    (hp : p ∈ Y) (he : H^2 ≤ B*(slice Y e (e.offset p)).card) :
    (e,e.offset p) ∈ planes Y B H := by
  refine mem_biUnion.mpr ⟨e,mem_univ _,mem_image.mpr ⟨e.offset p,?_,rfl⟩⟩
  exact mem_filter.mpr ⟨mem_image_of_mem _ hp,he⟩

theorem extract {X Y : Finset Lattice} {A B C H R : ℕ}
    (hX : X ⊆ Y) (hY : Y.card ≤ A*R^2) (hR : B*A*C^3 < R) (hH : R ≤ C*H)
    (hf : ∀ p ∈ X, Forces p Y B H) :
    ∃ P : Finset Plane, P.card ≤ 6*(B*A*C^2) ∧
      (∀ p ∈ X, ∃ l ∈ P, On l p) ∧
      (∀ l ∈ P, R^2 ≤ (C^2*B)*(Y.filter (On l)).card) := by
  have hr : 0 < R := by omega
  have hh : 0 < H := by
    by_contra! h
    rw [show H=0 by omega,mul_zero] at hH
    omega
  have hm : B*Y.card < H^3 := by
    by_contra! hc
    have h₁ := Nat.pow_le_pow_left hH 3
    rw [mul_pow] at h₁
    have h₂ := h₁.trans (Nat.mul_le_mul_left (C^3) (hc.trans (Nat.mul_le_mul_left B hY)))
    have h₃ : R * R^2 ≤ (B*A*C^3)*R^2 := by
      calc
        _ = R^3 := by ring
        _ ≤ _ := h₂
        _ = _ := by ring
    exact hR.not_ge (Nat.le_of_mul_le_mul_right h₃ (by positivity))
  refine ⟨planes Y B H,?_,?_,?_⟩
  · have he (e : Dir) : (heavy Y B H e).card ≤ B*A*C^2 := by
      have ha := (heavy_card Y B H e).trans (Nat.mul_le_mul_left _ hY)
      have hb := ha.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH 2)))
      rw [mul_pow] at hb
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < H^2)
      exact hb.trans_eq (by ring)
    apply card_biUnion_le.trans
    have hi := sum_le_sum (s:=(univ:Finset Dir))
      (f:=fun e => ((heavy Y B H e).image (fun b => (e,b))).card)
      (g:=fun _ => B*A*C^2) (fun e _ => card_image_le.trans (he e))
    rw [sum_const,smul_eq_mul,card_univ,show Fintype.card Dir=6 by decide] at hi
    exact hi
  · intro p hp
    obtain ⟨e,he⟩ := (cubic_or_plane (hf p hp) hh).resolve_left hm.not_ge
    exact ⟨(e,e.offset p),heavy_mem (hX hp) he,rfl⟩
  · intro l hl
    obtain ⟨e,_,hv⟩ := mem_biUnion.mp hl
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    have h := (mem_filter.mp hb).2
    have h' := (Nat.pow_le_pow_left hH 2)
    rw [mul_pow] at h'
    rw [mul_assoc]
    exact h'.trans (Nat.mul_le_mul_left _ h)

def FilterHits : Prop :=
  ∀ A : ℕ, ∃ B C N₀ : ℕ, ∀ R : ℕ, N₀ ≤ R → ∀ u : Field,
    HarmonicIn (30*R-1) u → (suppIn u (30*R)).card ≤ A*R^2 →
    ∃ H : ℕ, R ≤ C*H ∧ ∀ p ∈ suppIn u R, Forces p (suppIn u (2*R)) B H

theorem local_of_filter (h : FilterHits) : LocalInverse := by
  intro A
  obtain ⟨B,C,N₀,h⟩ := h A
  refine ⟨6*(B*A*C^2),N₀+B*A*C^3+1,?_⟩
  intro R hr u hu hb
  obtain ⟨H,hh,hf⟩ := h R (by omega) u hu hb
  have ha := (card_le_card (supp_mono u (show 2*(R:ℤ) ≤ 30*R by omega))).trans hb
  obtain ⟨P,hp,hc,_⟩ := extract (supp_mono u (show (R:ℤ) ≤ 2*R by omega)) ha
    (by omega : B*A*C^3 < R) hh hf
  exact ⟨P,hp,hc⟩

end
end Sparse3D.ShiftCount
