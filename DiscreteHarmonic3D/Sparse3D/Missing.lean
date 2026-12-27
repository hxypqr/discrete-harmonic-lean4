import Sparse3D.Mixed
import Sparse3D.Front
import Sparse3D.Rectangle

/-! Quantitative isolation on a finite cube. The auxiliary factors may
define arbitrary affine hyperplanes and may have complex coefficients. -/
namespace Sparse3D
noncomputable section

def covered (ls : List Form) (d r : ℤ) (u : Field) : Prop :=
  ∀ x y z, InBox r x y z → u (x,y,z) ≠ 0 →
    x-y=d ∨ ∃ l ∈ ls, Form.eval l (x,y,z) = 0

theorem isolate_stack {ls : List Form} {d r : ℤ} {u : Field}
    (hs : covered ls d r u) : StackIn r (isolate ls u) {d} := by
  intro x y z hp h
  obtain ⟨hu,hv⟩ := (isolate_ne ls u _).mp h
  rcases hs x y z hp hu with hd|⟨l,hl,h₀⟩
  · exact Finset.mem_singleton.mpr hd
  · exact (hv l hl h₀).elim

theorem isolate_recursions {ls : List Form} {d r J : ℤ} {u : Field}
    (hu : HarmonicIn r u) (hs : covered ls d r u) (hJ : J+6*(ls.length+1) ≤ r) :
    VanishIn J (F^[ls.length+1] (isolate ls u)) ∧
    VanishIn J (B^[ls.length+ls.length+1] (isolate ls u)) := by
  have hp := isolate_poly hu ls
  have hf := plane_tangent (k:=ls.length+1) (isolate_stack hs) (hp.mono (by omega))
  have hb := mixed_B ls.length ls.length (hp.mono (by omega)) hf
  exact ⟨hf.mono (by omega),hb.mono (by omega)⟩

/-- The manuscript's missing-point estimate on the selected plane.
The number of planes including the selected one is d = ls.length + 1.
The loss is at most (5d−4)(2J+1), with a 6d buffer. -/
theorem isolated_missing {ls : List Form} {d r J j z : ℤ} {u : Field}
    (hu : HarmonicIn r u) (hs : covered ls d r u) (hJ : J+6*(ls.length+1) ≤ r)
    (hq : InBox J (j+d) j z) (hn : u (j+d,j,z) ≠ 0)
    (hpriv : ∀ l ∈ ls, Form.eval l (j+d,j,z) ≠ 0) :
    (missing u d J).card ≤ (5*ls.length+1)*(2*J+1).toNat := by
  have h := isolate_recursions hu hs hJ
  have he := (isolate_ne ls u _).mpr ⟨hn,hpriv⟩
  have hb := rectangle_missing hq he h.1 h.2
  have inc : missing u d J ⊆ missing (isolate ls u) d J := by
    intro p hp
    obtain ⟨hm,h0⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hm,?_⟩
    by_contra hne
    exact ((isolate_ne ls u _).mp hne).1 h0
  exact (Finset.card_le_card inc).trans (hb.trans (Nat.mul_le_mul_right _ (by omega)))

/-- Lower bound on the number of surviving sites, with the offset retained. -/
theorem isolated_count {ls : List Form} {d r J j z : ℤ} {u : Field}
    (hu : HarmonicIn r u) (hs : covered ls d r u) (hJ : J+6*(ls.length+1) ≤ r)
    (hq : InBox J (j+d) j z) (hn : u (j+d,j,z) ≠ 0)
    (hpriv : ∀ l ∈ ls, Form.eval l (j+d,j,z) ≠ 0) :
    (2*J+1-|d|).toNat * (2*J+1).toNat ≤
      (within u d J).card + (5*ls.length+1)*(2*J+1).toNat := by
  rw [← plane_card,← area_split u]
  exact Nat.add_le_add_left (isolated_missing hu hs hJ hq hn hpriv) _

end
end Sparse3D
