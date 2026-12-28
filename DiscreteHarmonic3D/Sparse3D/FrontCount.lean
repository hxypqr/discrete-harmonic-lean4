import Sparse3D.RowEvolution
import Sparse3D.FrontDegree

/-! Each front has few missing heights. Count disjoint lines of
nonzero values to obtain the cubic lower bound. -/
noncomputable section
namespace Sparse3D.Front
open Polynomial Finset
open scoped Classical
variable {F : Type*} [_root_.Field F] [CharZero F] {A B C₀ c : F} {f : ℕ → ℕ → F}

def active (f : ℕ → ℕ → F) (N j : ℕ) :=
  (Icc N (2*N)).filter fun n => f j n ≠ 0

theorem many (h : Rec A B C₀ c f) (ha : A ≠ 0) (hc : c ≠ 0)
    {N j : ℕ} (hj : 4*j ≤ N) : 3*N ≤ 4 * (active f N j).card := by
  let bad := (Icc N (2*N)).filter fun n => ¬ f j n ≠ 0
  let g := fun n : ℕ => ((n-j:ℕ):F)
  have hi : Set.InjOn g (bad : Set ℕ) := by
    intro n hn m hm he
    obtain ⟨h₁,_⟩ := mem_Icc.mp (mem_filter.mp hn).1
    obtain ⟨h₂,_⟩ := mem_Icc.mp (mem_filter.mp hm).1
    have := Nat.cast_injective (R := F) he
    omega
  obtain ⟨hd,hne⟩ := degree h ha hc j
  have hs : bad.image g ⊆ (poly f j).roots.toFinset := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hn,hh⟩ := mem_filter.mp hn
    obtain ⟨hl,_⟩ := mem_Icc.mp hn
    rw [Multiset.mem_toFinset,mem_roots hne,IsRoot.def]
    unfold g
    rw [represent h (by omega),Nat.add_sub_of_le (by omega)]
    exact not_not.mp hh
  have hbad := (card_le_card hs).trans (Multiset.toFinset_card_le _)
  rw [card_image_of_injOn hi] at hbad
  have hle := hbad.trans ((card_roots' _).trans_eq hd)
  have he : (active f N j).card + bad.card = (Icc N (2*N)).card :=
    card_filter_add_card_filter_not ..
  rw [Nat.card_Icc] at he
  omega

theorem cubic {X : Type*} (h : Rec A B C₀ c f) (ha : A ≠ 0) (hc : c ≠ 0)
    (N : ℕ) (S : Finset X) (line : ℕ → ℕ → Finset X)
    (hs : ∀ j ∈ range (N/4+1), ∀ n ∈ active f N j, line j n ⊆ S)
    (hl : ∀ j ∈ range (N/4+1), ∀ n ∈ active f N j, n-j ≤ (line j n).card)
    (hd : ∀ j k n m, (j ≠ k ∨ n ≠ m) → Disjoint (line j n) (line k m)) :
    N^3 ≤ 32*S.card := by
  let J := range (N/4+1)
  let B' := fun j => (active f N j).biUnion (line j)
  have hB : ∀ j ∈ J, 9*N^2 ≤ 16*(B' j).card := by
    intro j hj
    have ht : 4*j ≤ N := by unfold J at hj; simp at hj; omega
    have he := many h ha hc ht
    have hsum : ∑ _n ∈ active f N j, 3*N ≤ ∑ n ∈ active f N j, 4*(line j n).card := by
      refine sum_le_sum fun n hn => ?_
      have h₁ := hl j hj n hn
      have h₂ := (mem_Icc.mp (mem_filter.mp hn).1).1
      omega
    rw [sum_const,nsmul_eq_mul,← mul_sum] at hsum
    unfold B'
    rw [card_biUnion (fun n _ m _ hnm => hd j j n m (.inr hnm))]
    nlinarith [Nat.mul_le_mul_right (3*N) he]
  have hj : (J : Set ℕ).PairwiseDisjoint B' := by
    intro j _ k _ hjk
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨n,_,hx⟩ := mem_biUnion.mp hx
    obtain ⟨m,_,hy⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (hd j k n m (.inl hjk)) hx hy
  have hsub : J.biUnion B' ⊆ S := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    obtain ⟨n,hn,hx⟩ := mem_biUnion.mp hx
    exact hs j hj n hn hx
  have hu := sum_le_sum hB
  rw [sum_const,nsmul_eq_mul,← mul_sum,← card_biUnion hj] at hu
  have hn : N ≤ 4 * J.card := by simp only [J,card_range]; omega
  nlinarith [card_le_card hsub,Nat.mul_le_mul_right (N^2) hn]

open Sparse3D.Blowup

/-- Count the Laurent rows inside an arbitrary finite set of sites.
The input identifies the nonzero normalized front coefficients and
embeds their monomials into the original support. -/
theorem cubic_rows {X : Type*} (h : Rec A B C₀ c f) (ha : A ≠ 0) (hc : c ≠ 0)
    {q : ℤ} {b : LP} {U : ℕ → ℤ → LP} (hu : RowEvolution q b U)
    (N : ℕ) (S : Finset X) (e : ℕ → ℕ → ℤ → X)
    (hinj : ∀ j k n m a z, e j n a = e k m z → j = k ∧ n = m ∧ a = z)
    (hr : ∀ j ∈ range (N/4+1), ∀ n ∈ active f N j, U (n+1) (q+n-j) ≠ 0)
    (hs : ∀ j ∈ range (N/4+1), ∀ n ∈ active f N j, ∀ z ∈
      (U (n+1) (q+n-j)).coeff.support, e j n z ∈ S) :
    N^3 ≤ 32*S.card := by
  apply cubic h ha hc N S (fun j n => (U (n+1) (q+n-j)).coeff.support.image (e j n))
  · intro j hj n hn x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact hs j hj n hn z hz
  · intro j hj n hn
    rw [card_image_of_injective _ (fun a z he => (hinj j j n n a z he).2.2)]
    exact (hu.row_count n j (hr j hj n hn)).le
  · intro j k n m hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨z,_,hz⟩ := mem_image.mp hy
    obtain ⟨rfl,rfl,_⟩ := hinj k j m n z a hz
    simp at hne

end Sparse3D.Front
