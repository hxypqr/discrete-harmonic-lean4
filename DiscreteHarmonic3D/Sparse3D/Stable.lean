import Sparse3D.Global

namespace Sparse3D
noncomputable section
open Finset
open scoped Classical

lemma remove_unwitnessed {u : Field} {P : Finset Plane} {r : ℤ}
    (h : FamilyCovers P r u) {l : Plane} (hn : ¬privateAt P u r l) :
    FamilyCovers (P.erase l) r u := by
  intro p hp
  by_contra! he
  obtain ⟨m,hm,ho⟩ := h _ hp
  have h' : m=l := by
    by_contra h'
    exact he m (mem_erase.mpr ⟨h',hm⟩) ho
  subst m
  exact hn ⟨p,mem_filter.mpr ⟨hp,ho,he⟩⟩

/-- Shrink the covering cube by a bounded number of layers until every
remaining plane has a private point with enough buffer to isolate it. -/
theorem stable_subfamily {u : Field} {P : Finset Plane} {r : ℤ}
    (hc : FamilyCovers P r u) :
    ∃ W ⊆ P, ∃ J : ℤ, r-6*(P.card:ℤ)^2 ≤ J ∧ J+6*W.card ≤ r ∧
       FamilyCovers W (J+6*W.card) u ∧ ∀ l ∈ W, privateAt W u J l := by
  induction P using Finset.strongInductionOn generalizing r with
  | _ P ih =>
    let J := r-6*(P.card:ℤ)
    by_cases h : ∀ l ∈ P, privateAt P u J l
    · have he : J+6*P.card = r := by unfold J; omega
      refine ⟨P,Subset.rfl,J,?_,he.le,he.symm ▸ hc,h⟩
      unfold J
      have : (P.card:ℤ) ≤ (P.card:ℤ)^2 := by
        rcases Nat.eq_zero_or_pos P.card with hp|hp
        · simp [hp]
        · have : 1 ≤ (P.card:ℤ) := by omega
          nlinarith
      omega
    push Not at h
    obtain ⟨l,hl,hn⟩ := h
    have h' := remove_unwitnessed (hc.mono (show J ≤ r by unfold J; omega)) hn
    obtain ⟨W,hW,J',h₁,h₂,h₃,h₄⟩ := ih _ (erase_ssubset hl) h'
    have he : (P.card:ℤ) = ((P.erase l).card:ℤ)+1 := by
      have := card_erase_add_one hl
      omega
    refine ⟨W,hW.trans (erase_subset _ _),J',?_,?_,h₃,h₄⟩
    · unfold J at h₁
      rw [he] at h₁ ⊢
      nlinarith [Int.natCast_nonneg (P.erase l).card]
    · unfold J at h₂
      omega

/-- A planar cover of a finite cube forces near-maximal occupation of
a central plane through the origin. The error is explicit. -/
theorem centered_lower {u : Field} {P : Finset Plane} {r : ℤ} {K : ℕ}
    (hu : normalized u) (hc : FamilyCovers P r u) (hk : P.card ≤ K)
    (hr : 6*(K:ℤ)^2 ≤ r) :
    (2*r+1).toNat^2 ≤ (suppIn u r).card +
      (24*K^2+5*K)*(2*r+1).toNat := by
  obtain ⟨W,hW,J,h₁,h₂,h₃,h₄⟩ := stable_subfamily hc
  have he : 6*(P.card:ℤ)^2 ≤ 6*(K:ℤ)^2 := by gcongr
  have hj : 0 ≤ J := by omega
  have hle : J ≤ r := by omega
  have hm : (0,0,0) ∈ suppIn u (J+6*W.card) :=
    mem_filter.mpr ⟨mem_box.mpr (by unfold InBox; omega),hu.2⟩
  obtain ⟨l,hl,hq⟩ := h₃ _ hm
  have hzero : l.2 = 0 := by
    rcases l with ⟨e,b⟩
    cases e <;> simp [On,Dir.offset,Dir.push] at hq ⊢ <;> omega
  have hp := private_lower (hu.1.in_box _) h₃ hl (h₄ l hl) le_rfl
  have hsize : (privateSites W u J l).card ≤ (suppIn u r).card :=
    card_le_card ((filter_subset _ _).trans (supp_mono u hle))
  rw [section_card,hzero,abs_zero,sub_zero,← pow_two] at hp
  have hK := (card_le_card hW).trans hk
  have hsmall : (2*J+1).toNat ≤ (2*r+1).toNat := by omega
  have hcnt : (2*J+1).toNat^2 ≤ (suppIn u r).card + 5*K*(2*r+1).toNat :=
    hp.trans (Nat.add_le_add hsize (Nat.mul_le_mul (by omega) hsmall))
  let A := (2*r+1).toNat
  let B := (2*J+1).toNat
  have hd : A ≤ B+12*K^2 := by
    unfold A B
    have hx : ((K^2:ℕ):ℤ) = (K:ℤ)^2 := by norm_cast
    omega
  have hm' := Nat.mul_le_mul_right (A+B) hd
  have he' := Nat.mul_le_mul_left (12*K^2) (show A+B ≤ 2*A by omega)
  have err : A^2 ≤ B^2 + 24*K^2*A := by nlinarith
  change B^2 ≤ (suppIn u r).card + 5*K*A at hcnt
  rw [Nat.add_mul]
  exact err.trans (by change B^2 + 24*K^2*A ≤ (suppIn u r).card + (24*K^2*A+5*K*A); omega)

end
end Sparse3D
