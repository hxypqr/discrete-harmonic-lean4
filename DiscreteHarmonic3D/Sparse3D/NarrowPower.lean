import Sparse3D.FilterLift
import Sparse3D.Narrow

/-! Local slabs in any of the six charts annihilate the mixed power. -/
namespace Sparse3D.ShiftCount
open Finset Tiling
open scoped Classical
noncomputable section

variable {r s : ℤ} {M k : ℕ} {u : Field}

lemma vanish_at {p : Lattice} (h : VanishIn r u) (hp : p ∈ box r) :
    u p = 0 := h _ _ _ (mem_box.mp hp)

lemma leg_vanish (e : Dir) (h : VanishIn r u) :
    VanishIn (r-1) (leg e u) := by
  intro x y z hp
  have hh := plus_box (mem_box.mpr hp) (show e.pull (1,1,0) ∈ box 1 from
    (e.box_pull _ _).mpr (mem_box.mpr (by unfold InBox;omega)))
  rw [sub_add_cancel] at hh
  rw [leg,vanish_at h hh,h _ _ _ (by unfold InBox at *;omega),add_zero]

lemma leg_power_vanish (e : Dir) (k : ℕ) (h : VanishIn r u) :
    VanishIn (r-k) ((leg e)^[k] u) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,← sub_sub]
    exact leg_vanish _ ih

lemma mixed_vanish (M : ℕ) (L : List Dir) (h : VanishIn r u) :
    VanishIn (r-L.length*M) (mixed M L u) := by
  induction L generalizing r u with
  | nil => simpa [mixed]
  | cons e L ih =>
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (L.length*(M:ℤ)),← sub_sub]
    exact ih (leg_power_vanish e M h)

lemma mixed_perm {L K : List Dir} (h : L.Perm K) (M : ℕ) (u : Field) :
    mixed M L u = mixed M K u := by
  induction h generalizing u with
  | nil => rfl
  | cons e _ ih => exact ih ((leg e)^[M] u)
  | swap e d L =>
    exact congrArg (mixed M L) ((leg_comm e d).iterate_iterate M M u)
  | trans _ _ h₁ h₂ => exact (h₁ u).trans (h₂ u)

lemma axes_size : axes.length = 6 := by rw [axes,length_toList,card_univ];rfl

lemma power_from_one (e : Dir) (hk : k ≤ M)
    (h : VanishIn r ((leg e)^[k] u)) :
    VanishIn (r-6*M) (D^[M] u) := by
  have he : e ∈ axes := by simp [axes]
  have he' := List.perm_cons_erase he
  have hd : (axes.erase e).length = 5 := by
    have := he'.length_eq
    rw [axes_size,List.length_cons] at this
    omega
  rw [← mixed_eq,mixed_perm he']
  have h' := leg_power_vanish e (M-k) h
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel hk] at h'
  apply van_mono (mixed_vanish M (axes.erase e) h')
  rw [hd]
  omega

lemma unchart_vanish (e : Dir) (h : VanishIn r (u ∘ e.pull)) : VanishIn r u := by
  intro x y z hp
  have hh := vanish_at h ((e.box_push _ (x,y,z)).mpr (mem_box.mpr hp))
  simpa only [Function.comp_apply,Dir.pull_push] using hh

lemma shift_leg (p : Lattice) (e : Dir) : Function.Commute (shift p) (leg e) := by
  intro v
  funext q
  simp [leg,shift,add_assoc]

lemma shift_mixed (p : Lattice) (M : ℕ) (L : List Dir) :
    Function.Commute (shift p) (mixed M L) := by
  induction L with
  | nil => intro v; rfl
  | cons d L ih =>
    intro v
    change shift p (mixed M L ((leg d)^[M] v)) = mixed M L ((leg d)^[M] (shift p v))
    rw [ih _, (shift_leg p d).iterate_right M v]

lemma shifted_power (p : Lattice) (M : ℕ) (u : Field) :
    D^[M] (shift p u) = shift p (D^[M] u) := by
  rw [← mixed_eq,← mixed_eq,shift_mixed _ _ _ _]

lemma chart_count {p : Lattice} (e : Dir) (hp : p ∈ box r) :
    (suppIn (chart p e u) s).card ≤ (suppIn u (r+s)).card := by
  apply le_trans _ (local_card u p r s hp)
  rw [← card_image_of_injective _ e.inj]
  apply card_le_card
  rintro q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  obtain ⟨hx,hne⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(e.box_pull _ _).mpr hx,hne⟩

theorem narrow_power {L b : ℤ} {p : Lattice} {R A : ℕ} {e : Dir}
    (hL : 256 ≤ L) (hsmall : L ≤ R) (hp : p ∈ box (20*R))
    (hh : HarmonicIn (30*R-1) u) (hb : (suppIn u (30*R)).card ≤ A*R^2)
    (h : Narrow (chart p e u) L b)
    (hm : 4*(A*R^2) ≤ M * L.toNat^2) (hbuf : 64*(M:ℤ) ≤ L) :
    VanishIn (L/8) (shift p (D^[M] u)) := by
  let v := chart p e u
  have hv : HarmonicIn L v := e.harm (shift_local (hh.mono (by omega)) hp)
  have hcount : (suppIn v (L/2)).card ≤ A*R^2 :=
    (chart_count e hp).trans ((card_le_card
      (supp_mono u (show 20*(R:ℤ)+L/2 ≤ 30*R by omega))).trans hb)
  let T := active v (L/4)
  have hk : T.card ≤ M := by
    apply le_of_mul_le_mul_right _ (pow_pos (show 0 < L.toNat by omega) 2)
    exact (narrow_offsets hL hv h).trans ((Nat.mul_le_mul_left 4 hcount).trans hm)
  have hz := stack_F (hv.mono (show L/4 ≤ L by omega)) (active_stack v (L/4))
  change VanishIn (L/4-2*(T.card:ℤ)) (F^[T.card] (chart p e u)) at hz
  rw [← (chart_leg p e).iterate_right T.card u] at hz
  have hs : shift p ((leg e)^[T.card] u) = (leg e)^[T.card] (shift p u) :=
    (shift_leg p e).iterate_right T.card _
  have ho := unchart_vanish (u:=shift p ((leg e)^[T.card] u)) e hz
  rw [hs] at ho
  rw [← shifted_power]
  exact van_mono (power_from_one e hk ho) (by omega)

theorem power_vanish (n : ℕ) (h : VanishIn r u) :
    VanishIn (r-6*n) (D^[n] u) := by
  rw [← mixed_eq]
  have hv := mixed_vanish n axes h
  rw [axes_size] at hv
  exact hv

/-- A nonzero high power rules out every sufficiently large characteristic
slab about that site, with a uniform quantitative threshold. -/
theorem obstruction {A R j : ℕ} {p : Lattice} (hp : p ∈ box (10*R))
    (hh : HarmonicIn (30*R-1) u) (hb : (suppIn u (30*R)).card ≤ A*R^2)
    (hj : D^[j] u p ≠ 0) {L : ℤ} (hL : 256 ≤ L) (hs : L ≤ R)
    (hk : 4*(A*R^2) ≤ j * L.toNat^2) (hbuf : 64*(j:ℤ) ≤ L) (e : Dir) (b : ℤ) :
    ¬ Narrow (chart p e u) L b := by
  intro h
  have hp' : p ∈ box (20*R) := by
    rw [mem_box,InBox] at hp ⊢
    omega
  have hz := narrow_power hL hs hp' hh hb h hk hbuf
  have he := hz 0 0 0 (by unfold InBox;omega)
  exact hj (by simpa only [shift,show ((0,0,0):Lattice) = 0 from rfl,add_zero] using he)

end
end Sparse3D.ShiftCount
