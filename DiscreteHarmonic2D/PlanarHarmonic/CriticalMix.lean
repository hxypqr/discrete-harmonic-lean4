import PlanarHarmonic.Rolle

/-! # Critical rows by a positive two-state evolution
A common input to two adjacent outputs pays for their squared difference.
This replaces the entire interpolation, Gaussian bound and Jensen argument.
-/
noncomputable section
namespace PlanarHarmonic.Critical
open Real
set_option maxHeartbeats 900000

abbrev Rows := ℤ → ℤ → ℝ

/-- The evolution reads the main row at offsets 0,1,-1 and an auxiliary state at 0. -/
structure Mix (δ : ℝ) (x y z : Rows) : Prop where
  law : ∃ a b c d : ℝ, δ ≤ a ∧ δ ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a+b+c+d = 1 ∧
    ∀ i j, z (i+1) j = a*x i j + b*x i (j+1) + c*x i (j-1) + d*y i j

structure Chain (δ : ℝ) (x y : Rows) : Prop where
  pos : 0 < δ
  first : Mix δ x y x
  second : Mix δ x y y

variable {δ M : ℝ} {x y z : Rows}

def step (x : Rows) : Rows := fun i j => x i (j+1) - x i j

theorem Mix.shift (H : Mix δ x y z) : Mix δ (step x) (step y) (step z) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hs,h⟩ := H.law
  refine ⟨a,b,c,d,ha,hb,hc,hd,hs,fun i j => ?_⟩
  unfold Critical.step
  rw [h,h,add_sub_cancel_right,sub_add_cancel]
  ring

theorem Chain.shift (H : Chain δ x y) : Chain δ (step x) (step y) :=
  ⟨H.pos,H.first.shift,H.second.shift⟩

private lemma variance {a b c d u v w r s : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : a+b+c+d = 1)
    (h : s = a*u+b*v+c*w+d*r) :
    s^2 + a*(u-s)^2 + b*(v-s)^2 ≤ a*u^2+b*v^2+c*w^2+d*r^2 := by
  have e : s^2 + a*(u-s)^2 + b*(v-s)^2 + c*(w-s)^2 + d*(r-s)^2 =
      a*u^2+b*v^2+c*w^2+d*r^2 := by
    linear_combination s^2*hs + 2*s*h
  linarith only [e,mul_nonneg hc (sq_nonneg (w-s)),mul_nonneg hd (sq_nonneg (r-s))]

def energy (δ : ℝ) (n : ℕ) (x : Rows) (i j : ℤ) :=
  (x i j)^2 + (x i (j+1))^2 + (δ/2)*n*(step x i j)^2

theorem Mix.energy_le (H : Mix δ x y z) (hδ : 0 < δ) (n : ℕ) (i j : ℤ)
    (hx : ∀ k : ℤ, (k-j).natAbs ≤ 1 → energy δ n x i k ≤ M)
    (hy : energy δ n y i j ≤ M) :
    energy δ (n+1) z (i+1) j ≤ M := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hs,h⟩ := H.law
  have ha' := hδ.le.trans ha
  have hb' := hδ.le.trans hb
  have hu := variance hc hd hs (h i j)
  have hv := variance hc hd hs (h i (j+1))
  rw [add_sub_cancel_right] at hv
  have hstep : step z (i+1) j = a*step x i j + b*step x i (j+1) + c*step x i (j-1) +
      d*step y i j := by unfold step; rw [h,h,add_sub_cancel_right,sub_add_cancel]; ring
  have hdif : (step z (i+1) j)^2 ≤ a*(step x i j)^2 + b*(step x i (j+1))^2 +
      c*(step x i (j-1))^2 + d*(step y i j)^2 := by
    linarith only [variance hc hd hs hstep,mul_nonneg ha' (sq_nonneg (step x i j - step z (i+1) j)),
      mul_nonneg hb' (sq_nonneg (step x i (j+1) - step z (i+1) j))]
  have hh : δ/2*(step z (i+1) j)^2 ≤
      b*(x i (j+1)-z (i+1) j)^2 + a*(x i (j+1)-z (i+1) (j+1))^2 := by
    unfold step
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg (x i (j+1)-z (i+1) j)),
      mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (x i (j+1)-z (i+1) (j+1))),
      mul_nonneg hδ.le (sq_nonneg (2*x i (j+1)-z (i+1) j-z (i+1) (j+1)))]
  have h1 := mul_le_mul_of_nonneg_left (hx j (by simp)) ha'
  have h2 := mul_le_mul_of_nonneg_left (hx (j+1) (by omega)) hb'
  have h3 := mul_le_mul_of_nonneg_left (hx (j-1) (by omega)) hc
  have h4 := mul_le_mul_of_nonneg_left hy hd
  simp only [energy,sub_add_cancel,Nat.cast_add_one] at h1 h2 h3 h4 ⊢
  linarith only [hu,hv,hh,h1,h2,h3,h4,
    mul_le_mul_of_nonneg_left hdif (by positivity : 0 ≤ δ/2*n),
    mul_nonneg ha' (sq_nonneg (x i j - z (i+1) j)),
    mul_nonneg hb' (sq_nonneg (x i (j+1+1) - z (i+1) (j+1))),
    congrArg (fun t : ℝ => t * M) hs]

def Box (x y : Rows) (i j : ℤ) (r : ℕ) (M : ℝ) : Prop :=
  ∀ k : ℤ, (k-j).natAbs ≤ r → |x i k| ≤ M ∧ |y i k| ≤ M

theorem Chain.energy_bound (H : Chain δ x y) {i j : ℤ} {r : ℕ}
    (hb : Box x y i j r M) (n : ℕ) (k : ℤ) (hk : (k-j).natAbs+n+1 ≤ r) :
    energy δ n x (i+n) k ≤ 2*M^2 ∧ energy δ n y (i+n) k ≤ 2*M^2 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨h₁,h₂⟩ := hb k (by omega)
    obtain ⟨h₃,h₄⟩ := hb (k+1) (by omega)
    simp only [energy,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    have aux {a : ℝ} (h : |a| ≤ M) : a^2 ≤ M^2 := by
      rw [← sq_abs a]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    constructor <;> linarith only [aux h₁,aux h₂,aux h₃,aux h₄]
  | succ n ih =>
    rw [Nat.cast_add_one,← add_assoc]
    have hx : ∀ l : ℤ, (l-k).natAbs ≤ 1 → energy δ n x (i+n) l ≤ 2*M^2 :=
      fun l hl => (ih l (by omega)).1
    have hy := (ih k (by omega)).2
    exact ⟨H.first.energy_le H.pos _ _ _ hx hy,H.second.energy_le H.pos _ _ _ hx hy⟩

theorem Chain.smooth (H : Chain δ x y) {i j : ℤ} {r : ℕ}
    (hb : Box x y i j r M) {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hN : 4 ≤ δ*N*ε^2) (k : ℤ) (hk : (k-j).natAbs+N+1 ≤ r) :
    |step x (i+N) k| ≤ ε*M ∧ |step y (i+N) k| ≤ ε*M := by
  have hm := (abs_nonneg _).trans (hb j (by omega)).1
  have aux (z : Rows) (h : energy δ N z (i+N) k ≤ 2*M^2) :
      |step z (i+N) k| ≤ ε*M := by
    unfold energy at h
    have hδN : 0 < δ*(N:ℝ) := pos_of_mul_pos_left (by linarith : 0 < δ*N*ε^2) (sq_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply (mul_le_mul_iff_right₀ hδN).mp
    linarith only [h,sq_nonneg (z (i+N) k),sq_nonneg (z (i+N) (k+1)),
      mul_le_mul_of_nonneg_right hN (sq_nonneg M)]
  exact ⟨aux x (H.energy_bound hb N k hk).1,aux y (H.energy_bound hb N k hk).2⟩

theorem Chain.smooth_iterate (H : Chain δ x y) {i j : ℤ}
    {N : ℕ} {ε : ℝ} (hε : 0 < ε) (hN : 4 ≤ δ*N*ε^2)
    (l r : ℕ) (hb : Box x y i j (r+l*(N+1)) M) :
    Box (step^[l] x) (step^[l] y) (i+↑(l*N)) j r (ε^l*M) := by
  induction l generalizing i x y M with
  | zero =>
    simpa using hb
  | succ l ih =>
    have hb' : Box (step x) (step y) (i+N) j (r+l*(N+1)) (ε*M) := by
      rw [Nat.succ_mul] at hb
      intro k hk
      exact H.smooth hb hε hN k (by omega)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Nat.succ_mul,
      Nat.cast_add, add_comm (((l*N:ℕ):ℤ)), ← add_assoc, pow_succ,mul_assoc]
    exact ih H.shift hb'

theorem diff_eq (x : Rows) (i j : ℤ) (l n : ℕ) :
    diff l (fun m : ℕ => x i (j+m)) n = (step^[l] x) i (j+n) := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih =>
    rw [show diff (l+1) (fun m : ℕ => x i (j+m)) n =
        diff l (fun m : ℕ => x i (j+m)) (n+1) - diff l (fun m : ℕ => x i (j+m)) n by
      unfold diff;rw [Function.iterate_succ_apply'];rfl]
    rw [ih,ih,Function.iterate_succ_apply',Nat.cast_add_one,← add_assoc];rfl

theorem Chain.propagate (H : Chain δ x y) {i j : ℤ} (r : ℕ)
    (hb : Box x y i j r M) : |x (i+r) j| ≤ M ∧ |y (i+r) j| ≤ M := by
  induction r generalizing j with
  | zero => simpa using hb j (by omega)
  | succ r ih =>
    have h (k : ℤ) (hk : (k-j).natAbs ≤ 1) : |x (i+r) k| ≤ M ∧ |y (i+r) k| ≤ M :=
      ih fun a ha => hb a (by omega)
    have aux (z : Rows) (hz : Mix δ x y z) : |z (i+r+1) j| ≤ M := by
      obtain ⟨a,b,c,d,ha,hb',hc,hd,hs,he⟩ := hz.law
      rw [he]
      have hp := H.pos.le
      have hv {t X : ℝ} (hX : |X| ≤ M) (ht : 0 ≤ t) : |t*X| ≤ t*M := by
        rw [abs_mul,abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left hX ht
      exact (abs_add_le _ _).trans ((add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          (hv (h j (by omega)).1 (hp.trans ha)) (hv (h (j+1) (by omega)).1 (hp.trans hb'))))
          (hv (h (j-1) (by omega)).1 hc)))
        (hv (h j (by omega)).2 hd)).trans_eq (by rw [←add_mul,←add_mul,←add_mul,hs,one_mul]))
    rw [Nat.cast_add_one,←add_assoc]
    exact ⟨aux _ H.first,aux _ H.second⟩

end PlanarHarmonic.Critical
