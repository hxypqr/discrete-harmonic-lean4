import Sparse3D.Interpolation

/-! Local filter cancellation from the ordinary six-fold difference.
Every evaluation uses only a prescribed finite cube. -/
namespace Sparse3D.ShiftCount
open Finset Tiling
open scoped Classical
noncomputable section

variable {r s : ℤ} {M H : ℕ} {u : Field}

def leg (e : Dir) (v : Field) (p : Lattice) := v p + v (p + e.pull (1,1,0))

def axes := (univ : Finset Dir).toList
def D (u : Field) := axes.foldl (fun v e => leg e v) u

def mixed (M : ℕ) (L : List Dir) (u : Field) :=
  L.foldl (fun v e => (leg e)^[M] v) u

theorem leg_comm (e d : Dir) : Function.Commute (leg e) (leg d) := by
  intro u
  funext p
  simp only [leg]
  rw [add_right_comm p (e.pull _) (d.pull _)]
  ring

theorem mixed_comm (M : ℕ) (e : Dir) (L : List Dir) :
    Function.Commute (mixed M L) (leg e) := by
  induction L with
  | nil => intro u; rfl
  | cons d L ih =>
    intro u
    change mixed M L ((leg d)^[M] (leg e u)) = leg e (mixed M L ((leg d)^[M] u))
    rw [(leg_comm d e).iterate_left M u,ih _]

lemma mixed_succ (M : ℕ) (L : List Dir) (u : Field) :
    mixed (M+1) L u = mixed 1 L (mixed M L u) := by
  induction L generalizing u with
  | nil => rfl
  | cons d L ih =>
    change mixed (M+1) L ((leg d)^[M+1] u) = mixed 1 L (leg d (mixed M L ((leg d)^[M] u)))
    rw [ih,Function.iterate_succ_apply',(mixed_comm M d L) _]

lemma mixed_eq (M : ℕ) (u : Field) : mixed M axes u = D^[M] u := by
  induction M with
  | zero =>
    change mixed 0 axes u = u
    generalize axes = L
    induction L with
    | nil => rfl
    | cons d L ih => exact ih
  | succ m ih =>
    rw [mixed_succ,ih,Function.iterate_succ_apply']
    rfl

theorem van_mono (hu : VanishIn r u) (h : s ≤ r) : VanishIn s u := by
  intro x y z hp
  apply hu
  unfold InBox at *
  omega

lemma harmonic_sum {v : Field} (hu : HarmonicIn r u) (hv : HarmonicIn r v) :
    HarmonicIn r (u+v) := by
  intro x y z hp
  have a := hu x y z hp
  have b := hv x y z hp
  simp only [HarmonicAt,adjacency,Pi.add_apply] at *
  linear_combination a + b

lemma harmonic_smul (c : ℂ) (hu : HarmonicIn r u) :
    HarmonicIn r (c • u) := by
  intro x y z hp
  have a := hu x y z hp
  simp only [HarmonicAt,adjacency,Pi.smul_apply,smul_eq_mul] at *
  linear_combination c * a

lemma harmonic_leg (e : Dir) (hu : HarmonicIn (r+M) u) :
    HarmonicIn r ((leg e)^[M] u) := by
  induction M generalizing r u with
  | zero => simpa using hu
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h : HarmonicIn (1+(r+m)) u := hu.mono (by omega)
    have hp : e.pull (1,1,0) ∈ box 1 := by rw [Dir.box_pull,mem_box]; unfold InBox;omega
    have he : leg e u = u + shift (e.pull (1,1,0)) u := by
      funext p
      simp [leg,shift,add_comm p]
    rw [he]
    exact ih (harmonic_sum (hu.mono (by omega)) (shift_local h hp))

lemma harmonic_factor (a : Seed H) (w : Dir → Choice M → ℂ) (e : Dir)
    (hu : HarmonicIn (r+2*M*H) u) :
    HarmonicIn r (factor a w e u) := by
  let V := fun i : Choice M => w e i • shift (displacement a e i) u
  have hv (i) : HarmonicIn r (V i) := by
    exact harmonic_smul _ (shift_local (hu.mono (by omega)) (step_box a e i))
  have hs (S : Finset (Choice M)) : HarmonicIn r (∑ i ∈ S, V i) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      intro _ _ _ _
      simp [HarmonicAt,adjacency]
    | @insert i S hi ih =>
      rw [sum_insert hi]
      exact harmonic_sum (hv _) ih
  have he : factor a w e u = u + ∑ i, V i := by
    funext p
    simp only [factor,Pi.add_apply,Finset.sum_apply,V,Pi.smul_apply,shift,smul_eq_mul]
    simp only [add_comm p]
  rw [he]
  exact harmonic_sum (hu.mono (le_add_of_nonneg_right (by positivity))) (hs _)

theorem factor_comm (a : Seed H) (w : Dir → Choice M → ℂ) (d e : Dir) :
    Function.Commute (factor a w d) (leg e) := by
  intro u
  funext p
  simp only [factor,leg,mul_add,sum_add_distrib]
  simp_rw [add_right_comm p (e.pull (1,1,0))]
  ring

lemma chain_comm (a : Seed H) (w : Dir → Choice M → ℂ) (e : Dir) (L : List Dir) :
    Function.Commute (chain a w L) (leg e) := by
  induction L with
  | nil => intro u; rfl
  | cons d L ih =>
    intro u
    change factor a w d (chain a w L (leg e u)) = leg e (factor a w d (chain a w L u))
    rw [ih _,factor_comm a w d e _]

lemma pull_sum (e : Dir) (p q : Lattice) : e.pull (p+q) = e.pull p + e.pull q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨a,b,c⟩
  cases e <;> simp [Dir.pull,add_comm]

def chart (p : Lattice) (e : Dir) (u : Field) : Field := (shift p u) ∘ e.pull

lemma chart_leg (p : Lattice) (e : Dir) :
    Function.Semiconj (chart p e) (leg e) F := by
  intro u
  funext q
  obtain ⟨x,y,z⟩ := q
  simp only [chart,Function.comp_apply,shift,F,leg]
  rw [add_assoc,← pull_sum]
  simp

def pad (M H : ℕ) : ℤ := 2*(M:ℤ)*H + 3*M

lemma van_chart (p : Lattice) (e : Dir) (hp : p ∈ box r)
    (hu : VanishIn (r+s) u) : VanishIn s (chart p e u) := by
  intro x y z hx
  have h := plus_box hp ((e.box_pull _ _).mpr (mem_box.mpr hx))
  exact hu _ _ _ (mem_box.mp h)

theorem weights (M : ℕ) (a : Seed H) :
    ∃ w : Dir → Choice M → ℂ, ∀ (e : Dir) (v : Field) (r : ℤ),
      HarmonicIn (r + pad M H) v → VanishIn (r + pad M H) ((leg e)^[M] v) →
        VanishIn r (factor a w e v) := by
  have h (e : Dir) := stencil (M:=M) (s:=2*(a (e,false)).val+1)
    (t:=(a (e,true)).val+1) (r:=2*M*H) (by positivity) (by positivity) (by positivity)
    (by rw [mul_comm (2:ℤ) (M:ℤ),mul_assoc]; exact mul_le_mul_of_nonneg_left (by omega) (by positivity))
    (mul_le_mul_of_nonneg_left (by omega) (by positivity))
  choose w hw using h
  refine ⟨w,?_⟩
  intro e v r hh hz x y z hp
  let p := (x,y,z)
  have hp' : p ∈ box r := mem_box.mpr hp
  have hh' : HarmonicIn (pad M H) (chart p e v) := e.harm (shift_local hh hp')
  have hz' := van_chart p e hp' hz
  rw [(chart_leg p e).iterate_right M v] at hz'
  have hf : VanishIn (2*M*H) (F^[M] (chart p e v)) :=
    van_mono hz' (by unfold pad;omega)
  have hb := B_of_F (n:=M) hh' (van_mono hz' (by omega))
  have he := hw e (chart p e v) hf (van_mono hb (by unfold pad;omega))
  have h0 : e.pull (0,0,0) = 0 := by cases e <;> simp [Dir.pull]
  simp only [chart,Function.comp_apply,shift,h0,add_zero] at he
  exact he

lemma harmonic_chain (a : Seed H) (w : Dir → Choice M → ℂ) (L : List Dir)
    (hu : HarmonicIn (r+L.length*pad M H) u) :
    HarmonicIn r (chain a w L u) := by
  induction L generalizing r with
  | nil => simpa [chain] using hu
  | cons e L ih =>
    apply harmonic_factor
    apply ih
    apply hu.mono
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    unfold pad
    omega

theorem lift_chain (a : Seed H) (w : Dir → Choice M → ℂ)
    (hw : ∀ (e : Dir) (v : Field) (r : ℤ),
      HarmonicIn (r + pad M H) v → VanishIn (r + pad M H) ((leg e)^[M] v) →
        VanishIn r (factor a w e v))
    (L : List Dir) (hu : HarmonicIn (r+L.length*(2*pad M H)) u)
    (hz : VanishIn (r+L.length*pad M H) (mixed M L u)) :
    VanishIn r (chain a w L u) := by
  induction L generalizing r u with
  | nil => simpa [mixed,chain] using hz
  | cons e L ih =>
    have ht : HarmonicIn (r+(e::L).length*pad M H) u := hu.mono (by
      rw [mul_left_comm ((e::L).length:ℤ) 2 (pad M H)]
      have h : 0 ≤ ((e::L).length:ℤ)*pad M H := by unfold pad;positivity
      omega)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      show r+(L.length*pad M H+pad M H) = r+pad M H+L.length*pad M H by ring] at ht hz
    apply hw e (chain a w L u) r (harmonic_chain a w L ht)
    rw [← (chain_comm a w e L).iterate_right M u]
    refine ih ?_ hz
    apply harmonic_leg
    apply hu.mono
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    unfold pad
    have : 0 ≤ 2*(M:ℤ)*H := by positivity
    omega

/-- Uniform-order assertion in Section 3. Only ordinary unit shifts occur. -/
def UniformOrder : Prop :=
  ∀ A : ℕ, ∃ M N₀ : ℕ, 0 < M ∧ ∀ R : ℕ, N₀ ≤ R → ∀ u : Field,
    HarmonicIn (30*R-1) u → (suppIn u (30*R)).card ≤ A*R^2 →
    VanishIn (10*R) (D^[M] u)

theorem cancels_of_mixed {R : ℕ} (hr : 1000*M ≤ R) (hm : 0 < M)
    (hu : HarmonicIn (30*R-1) u) (hz : VanishIn (10*R) (D^[M] u)) :
    Cancels M R u := by
  intro a
  obtain ⟨w,hw⟩ := weights M a
  refine ⟨w,?_⟩
  have h₁ : 12*(M:ℤ)*scale M R ≤ R := by exact_mod_cast (scale_bounds hm hr).1
  have h₂ : 1000*(M:ℤ) ≤ R := by exact_mod_cast hr
  have h₃ : (axes.length:ℤ) = 6 := by
    rw [axes,length_toList,card_univ]
    rfl
  have hv : VanishIn R (chain a w axes u) := by
    apply lift_chain a w hw
    · apply hu.mono
      rw [h₃,pad]
      linarith
    · rw [mixed_eq]
      apply van_mono hz
      rw [h₃,pad]
      linarith
  rintro ⟨x,y,z⟩ hp
  exact hv x y z (mem_box.mp hp)

theorem cancellation_of_order (h : UniformOrder) : CancellationInput := by
  intro A
  obtain ⟨M,N,hm,hN⟩ := h A
  exact ⟨M,N+1000*M,hm,fun R hr u hu hb =>
    cancels_of_mixed (by omega) hm hu (hN R (by omega) u hu hb)⟩

theorem inverse_of_order (h : UniformOrder) : LocalInverse :=
  local_of_cancellation (cancellation_of_order h)

/-- The selected family has the mass lower bound of the manuscript,
as well as a uniform cardinality bound. -/
theorem heavy_cover (h : UniformOrder) (A : ℕ) :
    ∃ K N : ℕ, ∀ R : ℕ, N ≤ R → ∀ u : Field, HarmonicIn (30*R-1) u →
    (suppIn u (30*R)).card ≤ A*R^2 →
    ∃ P : Finset Plane, P.card ≤ 6*(K*A) ∧ FamilyCovers P R u ∧
    (∀ l ∈ P, R^2 ≤ K*((suppIn u (2*R)).filter (On l)).card) := by
  obtain ⟨M,N,hm,hN⟩ := h A
  refine ⟨budget M*(2000*M)^2,N+1000*M+budget M*A*(2000*M)^3+1,?_⟩
  intro R hr u hu hb
  obtain ⟨P,hP,hc,hw⟩ := cover_from_cancellation (M:=M) hm (by omega) (by omega)
    hb (cancels_of_mixed (by omega) hm hu (hN R (by omega) u hu hb))
  exact ⟨P,by rwa [mul_right_comm (budget M)],hc,by rwa [mul_comm (budget M)]⟩

end
end Sparse3D.ShiftCount
