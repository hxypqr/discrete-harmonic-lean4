import Sparse3D.CompactLimit

/-!
# Two-sided octant propagation

Use a two-index table of forward and backward powers. The harmonic
identity fills one diagonal from the next. This gives the Bezout step
without introducing an auxiliary polynomial ring.
-/

noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling

lemma power_table (k : ℕ) (C : ℕ → ℕ → ℂ) (h : C 0 0 ≠ 0)
    (he : ∀ m n : ℕ, m+n < 2*k → C (m+1) n + C m (n+1) = 6*C m n) :
    ∃ m, k ≤ m ∧ m ≤ 2*k ∧ (C m 0 ≠ 0 ∨ C 0 m ≠ 0) := by
  by_contra! hz
  have hx (n m : ℕ) (hm : k ≤ m) (hb : m+n ≤ 2*k) : C m n = 0 := by
    induction n generalizing m with
    | zero => exact (hz m hm (by omega)).1
    | succ n ih =>
      have hh := he m n (by omega)
      rw [ih (m+1) (by omega) (by omega),ih m hm (by omega)] at hh
      simpa using hh
  have hy (m n : ℕ) (hn : k ≤ n) (hb : m+n ≤ 2*k) : C m n = 0 := by
    induction m generalizing n with
    | zero => exact (hz n hn (by omega)).2
    | succ m ih =>
      have hh := he m n (by omega)
      rw [ih (n+1) (by omega) (by omega),ih n hn (by omega)] at hh
      simpa using hh
  have hz' (b m n : ℕ) (hb : 2*k ≤ b+m+n) (hm : m ≤ k) (hn : n ≤ k) : C m n = 0 := by
    induction b generalizing m n with
    | zero => exact hx _ _ (by omega) (by omega)
    | succ b ih =>
      by_cases hm' : m = k
      · exact hx _ _ (by omega) (by omega)
      by_cases hn' : n = k
      · exact hy _ _ (by omega) (by omega)
      have hh := he m n (by omega)
      rw [ih (m+1) n (by omega) (by omega) hn,ih m (n+1) (by omega) hm (by omega)] at hh
      exact (mul_eq_zero.mp (by simpa using hh.symm : 6*C m n = 0)).resolve_left (by norm_num)
  exact h (hz' (2*k) 0 0 (by omega) (by omega) (by omega))

abbrev Signs := Fin 3 → ℤ
def Signed (s : Signs) : Prop := ∀ i, s i = 1 ∨ s i = -1

lemma Signed.neg {s : Signs} (hs : Signed s) : Signed (-s) := by
  intro i
  simp only [Pi.neg_apply]
  rcases hs i with h|h <;> omega

def axis (s : Signs) : Fin 3 → Lattice := ![(s 0,0,0),(0,s 1,0),(0,0,s 2)]
def roll (s : Signs) (u : Field) (p : Lattice) : ℂ := ∑ i, u (p+axis s i)

lemma axis_mem {s : Signs} (hs : Signed s) (i : Fin 3) : axis s i ∈ box 1 := by
  have h₀ := hs 0
  have h₁ := hs 1
  have h₂ := hs 2
  fin_cases i <;> simp [axis,InBox] <;> omega

lemma roll_comm (s t : Signs) : Function.Commute (roll s) (roll t) := by
  intro u
  funext p
  simp only [roll]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg u (add_right_comm _ _ _)

lemma roll_add {s : Signs} (hs : Signed s) (u : Field) (p : Lattice) :
    roll s u p + roll (-s) u p = adjacency u p := by
  rcases p with ⟨x,y,z⟩
  have h₀ := hs 0
  have h₁ := hs 1
  have h₂ := hs 2
  simp [roll,Fin.sum_univ_three,axis,adjacency]
  rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;>
    rw [h₀,h₁,h₂] <;> simp only [neg_neg,sub_eq_add_neg] <;> ring

lemma roll_harm {u : Field} {r : ℤ} {s : Signs} (hs : Signed s) (hh : HarmonicIn (r+1) u) :
    HarmonicIn r (roll s u) := by
  have he : roll s u = shift (axis s 0) u + shift (axis s 1) u + shift (axis s 2) u := by
    funext p
    simp [roll,shift,Fin.sum_univ_three,add_comm p]
  rw [he]
  rw [add_comm] at hh
  exact harmonic_sum (harmonic_sum (shift_local hh (axis_mem hs _))
    (shift_local hh (axis_mem hs _))) (shift_local hh (axis_mem hs _))

lemma roll_iter_harm {u : Field} {r : ℤ} {s : Signs} (hs : Signed s) (m : ℕ)
    (hh : HarmonicIn (r+m) u) : HarmonicIn r ((roll s)^[m] u) := by
  induction m generalizing r with
  | zero => simpa using hh
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact roll_harm hs (ih (hh.mono (by omega)))


theorem octant {s : Signs} (hs : Signed s) {u : Field} {k : ℕ} {r : ℤ} {p : Lattice}
    (hp : p ∈ box r) (hh : HarmonicIn (r+2*k) u) (hn : u p ≠ 0) :
    ∃ m, k ≤ m ∧ m ≤ 2*k ∧ ((roll s)^[m] u p ≠ 0 ∨ (roll (-s))^[m] u p ≠ 0) := by
  let C (m n : ℕ) := (roll s)^[m] ((roll (-s))^[n] u) p
  have he (m n : ℕ) (hm : m+n < 2*k) : C (m+1) n + C m (n+1) = 6*C m n := by
    have hh' : HarmonicIn r ((roll s)^[m] ((roll (-s))^[n] u)) :=
      roll_iter_harm hs m (roll_iter_harm hs.neg n (hh.mono (by omega)))
    unfold C
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (roll (-s)),
        (roll_comm s (-s)).iterate_left m _,roll_add hs]
    exact hh' p.1 p.2.1 p.2.2 (mem_box.mp hp)
  exact power_table k C hn he

lemma roll_endpoint {s : Signs} (hs : Signed s) {u : Field} {p : Lattice}
    {g : Lattice → ℝ} (hadd : ∀ p q, g (p+q) = g p + g q) (h0 : g 0 = 0)
    {c : ℝ} (hpos : ∀ i, c ≤ g (axis s i)) {m : ℕ}
    (hv : (roll s)^[m] u p ≠ 0) : ∃ q ∈ box m, u (p+q) ≠ 0 ∧ m*c ≤ g q := by
  induction m generalizing p with
  | zero =>
    refine ⟨0,?_,by simpa,by simp [h0]⟩
    change ((0,0,0):Lattice) ∈ box _
    simp [InBox]
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hv
    obtain ⟨i, hi⟩ : ∃ i, (roll s)^[m] u (p+axis s i) ≠ 0 := by
      by_contra! h
      exact hv (Finset.sum_eq_zero fun i _ => h i)
    obtain ⟨q,hq,hu,hg⟩ := ih hi
    refine ⟨axis s i + q,?_,by rwa [← add_assoc],?_⟩
    · rw [Nat.cast_succ,add_comm (m:ℤ)]
      exact plus_box (axis_mem hs i) hq
    · rw [hadd,Nat.cast_succ]
      linarith [hpos i]

end Sparse3D.Blowup
