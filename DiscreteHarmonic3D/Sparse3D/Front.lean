import Sparse3D.Isolate

/-! A plane-supported polyharmonic function obeys a tangential recurrence.
Only the bottom exposed layer of the Laplace powers is needed. -/
namespace Sparse3D
noncomputable section

def Above (r d : ℤ) (u : Field) : Prop :=
  ∀ x y z, InBox r x y z → x-y < d → u (x,y,z) = 0

lemma Above.lap {r d : ℤ} {u : Field} (h : Above r d u) :
    Above (r-1) (d-1) (laplacian u) := by
  intro x y z hp hx
  unfold InBox at hp
  simp only [laplacian,adjacency]
  repeat rw [h _ _ _ (by unfold InBox; omega) (by omega)]
  ring

lemma Above.pow {r d : ℤ} {u : Field} (h : Above r d u) (k : ℕ) :
    Above (r-k) (d-k) (laplacian^[k] u) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.cast_add,Nat.cast_one,← sub_sub,← sub_sub]
    exact ih.lap

lemma Above.front {r d : ℤ} {u : Field} (h : Above r d u) (k : ℕ)
    {x y z : ℤ} (hp : InBox (r-2*k) x y z) (he : x-y=d) :
    (laplacian^[k] u) (x,y+k,z) = (F^[k] u) (x,y,z) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have h' := h.pow k
    unfold InBox at hp
    have he' : x+1-(y+1)=d := by omega
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' F]
    simp only [laplacian,adjacency,F,Nat.cast_add,Nat.cast_one,← add_assoc,add_sub_cancel_right]
    rw [show y+(k:ℤ)+1 = y+1+k by omega]
    rw [ih (x:=x+1) (y:=y+1) (by unfold InBox; omega) he',
      ih (x:=x) (y:=y) (by unfold InBox; omega) he]
    repeat rw [h' _ _ _ (by unfold InBox; omega) (by omega)]
    ring

lemma vanish_off {r d : ℤ} {u : Field} (h : StackIn r u {d}) (k : ℕ)
    {x y z : ℤ} (hp : InBox (r-k) x y z) (he : x-y≠d) :
    (F^[k] u) (x,y,z) = 0 := by
  induction k generalizing x y with
  | zero =>
    simp only [Nat.cast_zero,sub_zero] at hp
    by_contra hh
    exact he (Finset.mem_singleton.mp (h _ _ _ hp hh))
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [F]
    unfold InBox at hp
    rw [ih (x:=x) (y:=y) (by unfold InBox; omega) he,
      ih (x:=x+1) (y:=y+1) (by unfold InBox; omega) (by omega),add_zero]

theorem plane_tangent {r d : ℤ} {u : Field} {k : ℕ}
    (hs : StackIn r u {d}) (h : VanishIn (r-k) (laplacian^[k] u)) :
    VanishIn (r-2*k) (F^[k] u) := by
  have hh : Above r d u := by
    intro x y z hp hx
    by_contra h
    exact hx.ne (Finset.mem_singleton.mp (hs _ _ _ hp h))
  intro x y z hp
  by_cases he : x-y=d
  · rw [← hh.front k hp he]
    exact h _ _ _ (by unfold InBox at *; omega)
  · exact vanish_off hs k (by unfold InBox at *; omega) he

end
end Sparse3D
