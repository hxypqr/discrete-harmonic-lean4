import Sparse3D.Isolate

namespace Sparse3D
noncomputable section

lemma lap_F (u : Field) : laplacian (F u) = F (laplacian u) := by
  funext ⟨x,y,z⟩
  simp only [laplacian,adjacency,F,sub_add_cancel,add_sub_cancel_right]
  ring

lemma B_decompose (u : Field) : B u = laplacian u + H (F u) := by
  funext ⟨x,y,z⟩
  simp only [B,laplacian,adjacency,H,F,Pi.add_apply,sub_add_cancel]
  ring

lemma B_add (u v : Field) : B (u+v) = B u + B v := by
  funext ⟨x,y,z⟩
  simp only [B,Pi.add_apply]
  ring

lemma VanishIn.lap {r : ℤ} {u : Field} (h : VanishIn r u) :
    VanishIn (r-1) (laplacian u) := by
  intro x y z hp
  unfold InBox at hp
  simp only [laplacian,adjacency]
  repeat rw [h _ _ _ (by unfold InBox; omega)]
  ring

lemma VanishIn.tangent {r : ℤ} {u : Field} (h : VanishIn r u) :
    VanishIn (r-1) (F u) := by
  intro x y z hp
  unfold InBox at hp
  simp only [F]
  repeat rw [h _ _ _ (by unfold InBox; omega)]
  ring

lemma VanishIn.aux {r : ℤ} {u : Field} (h : VanishIn r u) :
    VanishIn (r-1) (H u) := by
  intro x y z hp
  unfold InBox at hp
  simp only [H]
  repeat rw [h _ _ _ (by unfold InBox; omega)]
  ring

lemma VanishIn.vertical {r : ℤ} {u : Field} (h : VanishIn r u) (n : ℕ) :
    VanishIn (r-n) (B^[n] u) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    intro x y z hp
    unfold InBox at hp
    rw [Function.iterate_succ_apply']
    simp only [B]
    repeat rw [ih _ _ _ (by unfold InBox; omega)]
    ring

/-- The binomial-ideal step with explicit loss of two layers per factor. -/
theorem mixed_B (i j : ℕ) {u : Field} {r : ℤ}
    (hp : VanishIn r (laplacian^[i+1] u)) (hf : VanishIn r (F^[j+1] u)) :
    VanishIn (r-2*((i+j+1:ℕ):ℤ)) (B^[i+j+1] u) := by
  rw [Function.iterate_succ_apply,B_decompose,iter_add B B_add,
    iter_comm B H (fun v => (HB v).symm)]
  apply VanishIn.add
  · cases i with
    | zero =>
      change VanishIn r (laplacian u) at hp
      exact (hp.vertical _).mono (by omega)
    | succ i =>
      rw [Function.iterate_succ_apply] at hp
      have hf' := hf.lap
      rw [← iter_comm F laplacian (fun v => (lap_F v).symm)] at hf'
      rw [show i+1+j=i+j+1 by omega]
      exact (mixed_B i j (hp.mono (show r-1 ≤ r by omega)) hf').mono (by omega)
  · cases j with
    | zero =>
      change VanishIn r (F u) at hf
      exact (hf.vertical _).aux.mono (by omega)
    | succ j =>
      rw [Function.iterate_succ_apply] at hf
      have hp' := hp.tangent
      rw [← iter_comm laplacian F lap_F] at hp'
      exact (mixed_B i j hp' (hf.mono (by omega))).aux.mono (by omega)
termination_by i+j

end
end Sparse3D
