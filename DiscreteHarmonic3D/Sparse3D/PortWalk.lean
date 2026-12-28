import Sparse3D.UniformByLimits

/-! A directed lattice walk with the sharp transverse ℓ¹ constraint. -/
noncomputable section
open Filter Topology MeasureTheory Metric TopologicalSpace
open scoped ENNReal Classical
namespace Sparse3D.Blowup
open Slices FiniteArea ShiftCount Tiling


def entry (p : Lattice) (i : Fin 3) := ![p.1,p.2.1,p.2.2] i
def taxicab (p : Lattice) := |p.1| + |p.2.1| + |p.2.2|

lemma entry_add (p q : Lattice) (i : Fin 3) : entry (p+q) i = entry p i + entry q i := by
  fin_cases i <;> simp [entry]

lemma entry_neg (p : Lattice) (i : Fin 3) : entry (-p) i = -entry p i := by
  fin_cases i <;> simp [entry]

lemma taxicab_add (p q : Lattice) : taxicab (p+q) ≤ taxicab p + taxicab q := by
  unfold taxicab
  change |p.1 + q.1| + |p.2.1 + q.2.1| + |p.2.2 + q.2.2| ≤ _
  linarith [abs_add_le p.1 q.1, abs_add_le p.2.1 q.2.1, abs_add_le p.2.2 q.2.2]

lemma neg_box {p : Lattice} {r : ℤ} (hp : p ∈ box r) : -p ∈ box r := by
  rcases p with ⟨x,y,z⟩
  simp only [show ∀ a b c : ℤ, -(a,b,c) = (-a,-b,-c) from fun _ _ _ => rfl,mem_box,InBox] at hp ⊢
  omega

lemma reflected_harm {u : Field} {r : ℤ} (hh : HarmonicIn r u) :
    HarmonicIn r (fun q => u (-q)) := by
  intro x y z hp
  have h := hh (-x) (-y) (-z) (by unfold InBox at *;omega)
  simp only [HarmonicAt,adjacency,show ∀ a b c : ℤ, -(a,b,c) = (-a,-b,-c) from fun _ _ _ => rfl,neg_add_rev,neg_sub,
    show ∀ x : ℤ, -1 + -x = -x - 1 by intro x; omega,
    show ∀ x : ℤ, 1 - x = -x + 1 by intro x; omega] at h ⊢
  linear_combination h

variable {u : Field} {r : ℤ} {p : Lattice}

lemma positive_step (hh : HarmonicIn (r+1) u) (hp : p ∈ box r) (hn : u p ≠ 0) (i : Fin 3) :
    ∃ q ∈ box 2, u (p+q) ≠ 0 ∧ 1 ≤ entry q i ∧ entry q i ≤ 2 ∧
      taxicab q ≤ 2 * entry q i := by
  rcases p with ⟨x,y,z⟩
  rw [mem_box, InBox] at hp
  fin_cases i
  · rcases port_x u x y z hn (hh _ _ _ (by unfold InBox; omega)) with h|h|h|h|h|h
    · refine ⟨(1,0,0), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(2,0,0), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(1,1,0), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(1,-1,0), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(1,0,1), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(1,0,-1), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
  · rcases port_y u x y z hn (hh _ _ _ (by unfold InBox; omega)) with h|h|h|h|h|h
    · refine ⟨(0,1,0), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(0,2,0), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(1,1,0), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(-1,1,0), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(0,1,1), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(0,1,-1), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
  · rcases port_z u x y z hn (hh _ _ _ (by unfold InBox; omega)) with h|h|h|h|h|h
    · refine ⟨(0,0,1), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(0,0,2), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(1,0,1), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(-1,0,1), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(0,1,1), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h
    · refine ⟨(0,-1,1), by norm_num [InBox], ?_, by norm_num [entry,taxicab]⟩
      simpa [sub_eq_add_neg] using h

lemma directed_step (hh : HarmonicIn (r+1) u) (hp : p ∈ box r) (hn : u p ≠ 0)
    (i : Fin 3) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ q ∈ box 2, u (p+q) ≠ 0 ∧ 1 ≤ s * entry q i ∧ s * entry q i ≤ 2 ∧
      taxicab q ≤ 2 * (s * entry q i) := by
  rcases hs with rfl|rfl
  · simpa using positive_step hh hp hn i
  obtain ⟨q,hq,hv,h₁,h₂,h₃⟩ := positive_step (reflected_harm hh) (neg_box hp)
    (by simpa using hn) i
  refine ⟨-q,neg_box hq,?_,?_⟩
  · simpa [neg_add_rev,add_comm] using hv
  · simp only [entry_neg,neg_mul,one_mul,neg_neg]
    rw [show taxicab (-q) = taxicab q by rcases q with ⟨a,b,c⟩;simp [taxicab]]
    exact ⟨h₁,h₂,h₃⟩

theorem directed_walk {k : ℕ} (hh : HarmonicIn (r+2*k) u) (hp : p ∈ box r) (hn : u p ≠ 0)
    (i : Fin 3) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ q ∈ box (2*k), u (p+q) ≠ 0 ∧ (k:ℤ) ≤ s * entry q i ∧ s * entry q i ≤ 2*k ∧
      taxicab q ≤ 2 * (s * entry q i) := by
  induction k with
  | zero =>
    refine ⟨0,?_,by simpa,?_⟩
    · change ((0,0,0):Lattice) ∈ box _
      simp [InBox]
    · fin_cases i <;> simp [taxicab,entry]
  | succ k ih =>
    obtain ⟨q,hq,hv,h₁,h₂,h₃⟩ := ih (hh.mono (by omega))
    obtain ⟨w,hw,hu,h₄,h₅,h₆⟩ := directed_step (hh.mono (by omega : r+2*(k:ℤ)+1 ≤ _))
      (plus_box hp hq) hv i hs
    refine ⟨q+w,?_,by rwa [← add_assoc],?_⟩
    · rw [show 2*(↑(k+1:ℕ):ℤ) = 2*k+2 by omega]
      exact plus_box hq hw
    · rw [entry_add,mul_add]
      have := taxicab_add q w
      omega

end Sparse3D.Blowup
