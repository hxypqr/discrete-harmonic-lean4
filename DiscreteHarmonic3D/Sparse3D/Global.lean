import Sparse3D.Closure

/-! Passing from uniform finite covers on large cubes to one global
finite family. A pigeonhole argument removes one active plane at a time. -/
namespace Sparse3D
open Finset Filter
open scoped Classical
noncomputable section

lemma supp_mono (u : Field) {r s : ℤ} (h : r ≤ s) : suppIn u r ⊆ suppIn u s := by
  rintro ⟨x,y,z⟩ hp
  obtain ⟨hb,hn⟩ := mem_filter.mp hp
  rw [mem_box,InBox] at hb
  exact mem_filter.mpr ⟨mem_box.mpr (by unfold InBox; omega),hn⟩

lemma FamilyCovers.mono {P : Finset Plane} {u : Field} {r s : ℤ}
    (h : FamilyCovers P s u) (hle : r ≤ s) : FamilyCovers P r u :=
  fun p hp => h p (supp_mono _ hle hp)

def UniformCover (k : ℕ) (u : Field) : Prop :=
  ∀ N : ℕ, ∃ P : Finset Plane, P.card ≤ k ∧ FamilyCovers P N u

lemma UniformCover.witness {k : ℕ} {u : Field} (h : UniformCover k u)
    {p : Lattice} (hp : u p ≠ 0) :
    ∃ l : Plane, On l p ∧ ∀ N : ℕ, ∃ P : Finset Plane,
      P.card ≤ k ∧ FamilyCovers P N u ∧ l ∈ P := by
  by_contra! hn
  have hni (e : Dir) := hn (e,e.offset p) rfl
  choose n hn' using hni
  let B := ∑ e : Dir, n e
  obtain ⟨N,hN,hp'⟩ := ((eventually_ge_atTop B).and (in_box_eventually p)).exists
  obtain ⟨P,hk,hc⟩ := h N
  obtain ⟨⟨e,b⟩,hl,he⟩ := hc p (mem_filter.mpr ⟨hp',hp⟩)
  change e.offset p = b at he
  subst b
  have hle : n e ≤ B := single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (mem_univ e)
  exact hn' e P hk (hc.mono (by exact_mod_cast hle.trans hN)) hl

theorem UniformCover.global {k : ℕ} {u : Field} (h : UniformCover k u) :
    ∃ P : Finset Plane, P.card ≤ k ∧ GlobalCover P u := by
  by_cases hn : ∃ p, u p ≠ 0
  · induction k generalizing u with
    | zero =>
      obtain ⟨p,hp⟩ := hn
      obtain ⟨l,_,ht⟩ := h.witness hp
      obtain ⟨P,hP,_,hl⟩ := ht 0
      exact ((card_pos.mpr ⟨l,hl⟩).not_ge hP).elim
    | succ k ih =>
      obtain ⟨p,hp⟩ := hn
      obtain ⟨l,_,ht⟩ := h.witness hp
      let v : Field := fun x => if On l x then 0 else u x
      have hh : UniformCover k v := by
        intro N
        obtain ⟨P,hP,hc,hl⟩ := ht N
        refine ⟨P.erase l,by have := card_erase_add_one hl; omega,?_⟩
        intro q hq
        obtain ⟨hm,hv⟩ := mem_filter.mp hq
        by_cases hq' : On l q
        · exact (hv (by simp [v,hq'])).elim
        obtain ⟨m,hm',ho⟩ := hc q (mem_filter.mpr ⟨hm,by simpa [v,hq'] using hv⟩)
        exact ⟨m,mem_erase.mpr ⟨fun he => hq' (he ▸ ho),hm'⟩,ho⟩
      have aux : ∃ P : Finset Plane, P.card ≤ k ∧ GlobalCover P v := by
        by_cases hz : ∃ p, v p ≠ 0
        · exact ih hh hz
        · exact ⟨∅,by simp,fun p hp => (hz ⟨p,hp⟩).elim⟩
      obtain ⟨P,hn,hv⟩ := aux
      refine ⟨insert l P, (card_insert_le _ _).trans (Nat.succ_le_succ hn),?_⟩
      intro q hq
      by_cases ho : On l q
      · exact ⟨l,mem_insert_self ..,ho⟩
      obtain ⟨m,hm,he⟩ := hv q (by simpa [v,ho] using hq)
      exact ⟨m,mem_insert_of_mem hm,he⟩
  · exact ⟨∅,by simp,fun p hp => (hn ⟨p,hp⟩).elim⟩

/-- The precise local cover assertion used below, separated from the
conditional reduction for global fields. Integer A is enough by rounding. -/
def LocalInverse : Prop :=
  ∀ A : ℕ, ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ u : Field,
    HarmonicIn (30*N-1) u → (suppIn u (30*N)).card ≤ A*N^2 →
    ∃ P : Finset Plane, P.card ≤ K ∧ FamilyCovers P N u

/-- Bounded quadratic growth along an unbounded subsequence. -/
def Sparse (u : Field) : Prop :=
  ∃ A : ℕ, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ (suppIn u n).card ≤ A*n^2

theorem proper_sparse {u : Field} (h : Algebraic.Proper u) : Sparse u := by
  obtain ⟨f,hf,hv⟩ := h
  refine ⟨f.totalDegree * 9,fun m => ⟨m+1,by omega,?_⟩⟩
  apply (Algebraic.polynomial_bound hf hv _).trans
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (3*(m+1))^2 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring

theorem cover_of_sparse (localThm : LocalInverse) {u : Field}
    (hu : Harmonic u) (hs : Sparse u) : ∃ P, GlobalCover P u := by
  obtain ⟨A,h⟩ := hs
  obtain ⟨K,N₀,hl⟩ := localThm (A*3600)
  have hcov : UniformCover K u := by
    intro m
    obtain ⟨n,hn,hc⟩ := h (30*(N₀+m+1))
    let R := n/30
    have hs : n ≤ 60*R := by unfold R; omega
    have hr : 30*(R:ℤ) ≤ n := by unfold R; omega
    have hb : (suppIn u (30*R)).card ≤ A*3600*R^2 := by
      apply (card_le_card (supp_mono u hr)).trans
      apply hc.trans
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      calc
        _ ≤ (60*R)^2 := Nat.pow_le_pow_left hs _
        _ = _ := by ring
    obtain ⟨P,hp,hf⟩ := hl R (by unfold R; omega) u (hu.in_box _) hb
    exact ⟨P,hp,hf.mono (by unfold R; omega)⟩
  obtain ⟨P,_,hh⟩ := hcov.global
  exact ⟨P,hh⟩

theorem global_equivalence (localThm : LocalInverse) {u : Field} (hu : Harmonic u) :
    (Sparse u ↔ ∃ P, GlobalCover P u) ∧
    ((∃ P, GlobalCover P u) ↔ Algebraic.Proper u) := by
  have h₁ := cover_of_sparse localThm hu
  have h₂ : (∃ P, GlobalCover P u) → Algebraic.Proper u := by
    rintro ⟨P,hP⟩
    exact Algebraic.proper_of_cover hP
  exact ⟨⟨h₁,proper_sparse ∘ h₂⟩,⟨h₂,h₁ ∘ proper_sparse⟩⟩

/-- The global closure, uniqueness and integer density conclusions from
a finite cover alone, without a local inverse assumption. -/
theorem finite_cover_classification {u : Field} (hu : Harmonic u)
    (h : ∃ P, GlobalCover P u) :
    ∃! P, GlobalCover P u ∧ Irredundant P u ∧
       (Algebraic.closure u = ⋃ l ∈ P, Algebraic.carrier l) ∧
       (∀ᶠ n : ℕ in atTop, (suppIn u n).card ≤ P.card * (2*n+1)^2 ∧
        P.card * (2*n+1)^2 ≤ (suppIn u n).card + cost P * (2*n+1)) := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,_,hq,hi⟩ := hP.minimal
  exact ⟨Q,⟨hq,hi,Algebraic.closure_eq hu hq hi,integral_density hu hq hi⟩,
    fun W hw => Algebraic.unique_cover hu hw.1 hw.2.1 hq hi⟩

end
end Sparse3D
