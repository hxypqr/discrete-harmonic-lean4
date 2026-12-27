import Mathlib

/-! Concrete lattice, nearest-neighbour harmonicity, and Wang's elementary port lemma.
The lattice coordinates in this development are `(x,y,z)`. -/
namespace Sparse3D

abbrev Lattice := ℤ × ℤ × ℤ
abbrev Field := Lattice → ℂ

def adjacency (u : Field) (p : Lattice) : ℂ :=
  u (p.1 + 1, p.2.1, p.2.2) + u (p.1 - 1, p.2.1, p.2.2) +
  u (p.1, p.2.1 + 1, p.2.2) + u (p.1, p.2.1 - 1, p.2.2) +
  u (p.1, p.2.1, p.2.2 + 1) + u (p.1, p.2.1, p.2.2 - 1)

def laplacian (u : Field) (p : Lattice) : ℂ := adjacency u p - 6 * u p
def HarmonicAt (u : Field) (p : Lattice) : Prop := adjacency u p = 6 * u p
def Harmonic (u : Field) : Prop := ∀ p, HarmonicAt u p
def support (u : Field) : Set Lattice := {p | u p ≠ 0}
def cube (R : ℤ) : Set Lattice :=
  {p | |p.1| ≤ R ∧ |p.2.1| ≤ R ∧ |p.2.2| ≤ R}
def ball (R : ℤ) : Set Lattice := {p | |p.1| + |p.2.1| + |p.2.2| ≤ R}

theorem harmonicAt_iff_laplacian_eq_zero (u : Field) (p : Lattice) :
    HarmonicAt u p ↔ laplacian u p = 0 := sub_eq_zero.symm

theorem laplacian_sub (u v : Field) (p : Lattice) :
    laplacian (u - v) p = laplacian u p - laplacian v p := by
  simp only [laplacian, adjacency, Pi.sub_apply]
  ring

theorem harmonic_defect_complement (u w : Field) (p : Lattice)
    (hu : HarmonicAt u p) : laplacian w p = -laplacian (u - w) p := by
  rw [laplacian_sub, (harmonicAt_iff_laplacian_eq_zero u p).mp hu]
  simp

/-- The six forward ports of color 1, derived directly from harmonicity. -/
theorem port_x (u : Field) (x y z : ℤ) (hp : u (x,y,z) ≠ 0)
    (hu : HarmonicAt u (x+1,y,z)) :
    u (x+1,y,z) ≠ 0 ∨ u (x+2,y,z) ≠ 0 ∨
    u (x+1,y+1,z) ≠ 0 ∨ u (x+1,y-1,z) ≠ 0 ∨
    u (x+1,y,z+1) ≠ 0 ∨ u (x+1,y,z-1) ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have he : x + 1 + 1 = x + 2 := by omega
  simp only [HarmonicAt, adjacency, he, add_sub_cancel_right, h₁, h₂,
    h₃, h₄, h₅, h₆, zero_add, add_zero, mul_zero] at hu
  exact hp hu

theorem port_y (u : Field) (x y z : ℤ) (hp : u (x,y,z) ≠ 0)
    (hu : HarmonicAt u (x,y+1,z)) :
    u (x,y+1,z) ≠ 0 ∨ u (x,y+2,z) ≠ 0 ∨
    u (x+1,y+1,z) ≠ 0 ∨ u (x-1,y+1,z) ≠ 0 ∨
    u (x,y+1,z+1) ≠ 0 ∨ u (x,y+1,z-1) ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have he : y + 1 + 1 = y + 2 := by omega
  simp only [HarmonicAt, adjacency, he, add_sub_cancel_right, h₁, h₂,
    h₃, h₄, h₅, h₆, zero_add, add_zero, mul_zero] at hu
  exact hp hu

theorem port_z (u : Field) (x y z : ℤ) (hp : u (x,y,z) ≠ 0)
    (hu : HarmonicAt u (x,y,z+1)) :
    u (x,y,z+1) ≠ 0 ∨ u (x,y,z+2) ≠ 0 ∨
    u (x+1,y,z+1) ≠ 0 ∨ u (x-1,y,z+1) ≠ 0 ∨
    u (x,y+1,z+1) ≠ 0 ∨ u (x,y-1,z+1) ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have he : z + 1 + 1 = z + 2 := by omega
  simp only [HarmonicAt, adjacency, he, add_sub_cancel_right, h₁, h₂,
    h₃, h₄, h₅, h₆, zero_add, add_zero, mul_zero] at hu
  exact hp hu

end Sparse3D
