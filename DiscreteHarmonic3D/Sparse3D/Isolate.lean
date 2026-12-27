import Sparse3D.Slab

/-! Multiplication by affine factors raises the local polyharmonic order
by at most one per factor. The conclusion keeps explicit buffers. -/
namespace Sparse3D
noncomputable section

structure Form where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

def Form.eval (l : Form) (p : Lattice) : ℂ :=
  l.a*(p.1:ℂ)+l.b*(p.2.1:ℂ)+l.c*(p.2.2:ℂ)+l.d
def Form.mul (l : Form) (u : Field) : Field := fun p => l.eval p * u p

def Form.comm (l : Form) (u : Field) : Field :=
  fun p => l.a * (u (p.1+1,p.2.1,p.2.2) - u (p.1-1,p.2.1,p.2.2)) +
    l.b * (u (p.1,p.2.1+1,p.2.2) - u (p.1,p.2.1-1,p.2.2)) +
    l.c * (u (p.1,p.2.1,p.2.2+1) - u (p.1,p.2.1,p.2.2-1))

lemma Form.leibniz (l : Form) (u : Field) :
    laplacian (l.mul u) = l.mul (laplacian u) + l.comm u := by
  funext ⟨x,y,z⟩
  simp only [laplacian,adjacency,mul,comm,eval,Pi.add_apply,Int.cast_add,Int.cast_sub,Int.cast_one]
  ring

lemma Form.transfer (l : Form) (u : Field) :
    laplacian (l.comm u) = l.comm (laplacian u) := by
  funext ⟨x,y,z⟩
  simp only [laplacian,adjacency,comm,sub_add_cancel,add_sub_cancel_right]
  ring

lemma lap_add (u v : Field) : laplacian (u + v) = laplacian u + laplacian v := by
  funext ⟨x,y,z⟩
  simp only [laplacian,adjacency,Pi.add_apply]
  ring

lemma iter_add (L : Field → Field) (hl : ∀ u v, L (u+v) = L u + L v)
    (n : ℕ) (u v : Field) : L^[n] (u+v) = L^[n] u + L^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,hl]

lemma iter_comm (L M : Field → Field) (hl : ∀ u, L (M u) = M (L u))
    (n : ℕ) (u : Field) : L^[n] (M u) = M (L^[n] u) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,hl,Function.iterate_succ_apply']

lemma VanishIn.mono {u : Field} {r s : ℤ} (h : VanishIn r u) (hle : s ≤ r) :
    VanishIn s u := by
  intro x y z hp
  exact h _ _ _ (by unfold InBox at *; omega)

lemma VanishIn.add {u v : Field} {r : ℤ} (h : VanishIn r u) (h' : VanishIn r v) :
    VanishIn r (u+v) := by
  intro x y z hp
  rw [Pi.add_apply,h _ _ _ hp,h' _ _ _ hp,add_zero]

lemma VanishIn.comm {u : Field} {r : ℤ} (h : VanishIn r u) (l : Form) :
    VanishIn (r-1) (l.comm u) := by
  intro x y z hp
  unfold InBox at hp
  simp only [Form.comm]
  rw [h _ _ _ (by unfold InBox; omega),h _ _ _ (by unfold InBox; omega),
      h _ _ _ (by unfold InBox; omega),h _ _ _ (by unfold InBox; omega),
      h _ _ _ (by unfold InBox; omega),h _ _ _ (by unfold InBox; omega)]
  ring

theorem Form.raise_order (l : Form) {n : ℕ} {u : Field} {r : ℤ}
    (h : VanishIn r (laplacian^[n] u)) :
    VanishIn (r-1) (laplacian^[n+1] (l.mul u)) := by
  induction n generalizing u with
  | zero =>
    change VanishIn r u at h
    intro x y z hp
    unfold InBox at hp
    change laplacian (l.mul u) (x,y,z) = 0
    simp only [laplacian,adjacency,mul]
    rw [h _ _ _ (by unfold InBox; omega),h _ _ _ (by unfold InBox; omega),
        h _ _ _ (by unfold InBox; omega),h _ _ _ (by unfold InBox; omega),
        h _ _ _ (by unfold InBox; omega),h _ _ _ (by unfold InBox; omega),
        h _ _ _ (by unfold InBox; omega)]
    ring
  | succ n ih =>
    rw [Function.iterate_succ_apply,l.leibniz,iter_add laplacian lap_add,
      iter_comm laplacian l.comm l.transfer]
    refine (VanishIn.add ?_ (h.comm l))
    rw [Function.iterate_succ_apply] at h
    exact ih h

def isolate : List Form → Field → Field
  | [],u => u
  | l::ls,u => l.mul (isolate ls u)

lemma isolate_ne (ls : List Form) (u : Field) (p : Lattice) :
    isolate ls u p ≠ 0 ↔ u p ≠ 0 ∧ ∀ l ∈ ls, Form.eval l p ≠ 0 := by
  induction ls with
  | nil => simp [isolate]
  | cons l ls ih =>
    simp only [isolate,Form.mul,mul_ne_zero_iff,ih,List.forall_mem_cons]
    tauto

theorem isolate_poly {u : Field} {r : ℤ} (hu : HarmonicIn r u) (ls : List Form) :
    VanishIn (r-ls.length) (laplacian^[ls.length+1] (isolate ls u)) := by
  induction ls with
  | nil =>
    intro x y z hp
    simp only [List.length_nil, Nat.cast_zero, sub_zero] at hp
    exact (harmonicAt_iff_laplacian_eq_zero u _).mp (hu _ _ _ hp)
  | cons l ls ih =>
    rw [isolate,List.length_cons,Nat.cast_add,Nat.cast_one,← sub_sub]
    exact l.raise_order ih

end
end Sparse3D
