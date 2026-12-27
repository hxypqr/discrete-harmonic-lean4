import PlanarHarmonic.Energy

/-! # From the single-shell estimate to exponential type
The exceptional sign and the threshold may change with the radius.
The one-shell estimate itself is a distinct, explicit hypothesis here.
-/
noncomputable section
namespace PlanarHarmonic
open Real Finset

def ShellBound (C : ℝ) (r₀ : ℕ) : Prop :=
  ∀ (v : Field), Harmonic v → ∀ r : ℕ, r₀ ≤ r →
    (count r (fun x => v x < 0) : ℝ) ≤ (r:ℝ)^2/256 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ r ∧ ∀ L : ℝ, 0 ≤ L →
      (∀ x, rad x ≤ r → |v x| ≤ L) →
      ∀ x, rad x ≤ r+k → |v x| ≤ exp (C*k)*L

private theorem sparse_count {P : Point → Prop} [DecidablePred P] {r : ℕ} (hr : 1 ≤ r)
    {c : ℝ} (hc : c ≤ 1/4096) (h : ¬Many c r P) :
    (count r P:ℝ) ≤ (r:ℝ)^2/256 := by
  unfold Many at h
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  refine (not_le.mp h).le.trans ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_)
  nlinarith [sq_nonneg ((r:ℝ)-1)]

theorem adaptive_step {u : Field} (hu : Harmonic u) {a b c C : ℝ} {r₀ : ℕ}
    (hC : 0 ≤ C) (hs : ShellBound C r₀) (hc : c ≤ 1/4096)
    {r : ℕ} (hr : 1 ≤ r) (hr₀ : r₀ ≤ r) (h : ¬Both u a b c r) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ r ∧ ∀ L : ℝ, 0 ≤ L →
      (∀ x, rad x ≤ r → |u x| + (1+|a|+|b|) ≤ L) →
      ∀ x, rad x ≤ r+k → |u x| + (1+|a|+|b|) ≤ exp ((C+3)*k)*L := by
  let B := 1+|a|+|b|
  have aux (v : Field) (hv : Harmonic v) (h₀ : ¬Many c r (fun x => v x < 0))
      (hd : ∀ x, |v x| ≤ |u x| + B) (he : ∀ x, |u x| ≤ |v x|+B) :
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ r ∧ ∀ L : ℝ, 0 ≤ L →
      (∀ x, rad x ≤ r → |u x| + B ≤ L) →
      ∀ x, rad x ≤ r+k → |u x| + B ≤ exp ((C+3)*k)*L := by
    obtain ⟨k,hk,hk',hh⟩ := hs v hv r hr₀ (sparse_count hr hc h₀)
    refine ⟨k,hk,hk',?_⟩
    intro L hl hL x hx
    have hmax := hh L hl (fun z hz => (hd z).trans (hL z hz)) x hx
    have hz := hL 0 (by simp)
    have hB : B ≤ L := by linarith [abs_nonneg (u 0)]
    have hg : 1 ≤ exp (C*k) := one_le_exp (by positivity)
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hi : 3 ≤ exp (3*k) := by linarith [add_one_le_exp (3*k)]
    rw [add_mul,exp_add]
    nlinarith only [he x,hmax,hB,le_mul_of_one_le_left hl hg,
      mul_le_mul_of_nonneg_left hi (show 0 ≤ exp (C*k)*L by positivity)]
  by_cases ha : Many c r (fun x => u x < a)
  · have hb : ¬Many c r (fun x => b < u x) := fun hb => h ⟨ha,hb⟩
    apply aux (fun x => b-u x) (hu.flip b)
    · simpa only [sub_neg] using hb
    · intro x; unfold B; linarith [abs_sub (b) (u x),abs_nonneg a]
    · intro x; unfold B; linarith [abs_sub_abs_le_abs_sub b (u x),
        abs_sub_abs_le_abs_sub (u x) b,abs_sub_comm b (u x),abs_nonneg a]
  · apply aux (fun x => u x-a) (hu.shift a)
    · simpa only [sub_neg] using ha
    · intro x; unfold B; linarith [abs_sub (u x) a,abs_nonneg b]
    · intro x; unfold B; linarith [abs_sub_abs_le_abs_sub (u x) a,abs_nonneg b]

theorem finite_type {u : Field} (hu : Harmonic u) {a b c C : ℝ} {r₀ : ℕ}
    (hC : 0 ≤ C) (hs : ShellBound C r₀) (hc : c ≤ 1/4096)
    (h : ¬Common u a b c) : ∃ M : ℝ, 0 < M ∧ Envelope u (2*(C+3)) M := by
  unfold Common at h
  push Not at h
  obtain ⟨N,hN⟩ := h
  let t := N+r₀+1
  let f : Field := fun x => |u x|+(1+|a|+|b|)
  obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image (diamond t) f
    ⟨0,(mem_diamond _ _).mpr (by simp)⟩
  have hfy : 0 < f y := by unfold f; positivity
  have hfull : ∀ n : ℕ, ∃ r, t ≤ r ∧ n ≤ r ∧ r ≤ t + 2*n ∧
      ∀ x, rad x ≤ r → f x ≤ f y*exp ((C+3)*r) := by
    intro n
    induction n with
    | zero =>
      exact ⟨t,le_rfl,by omega,by omega,fun x hx =>
        (hmax x ((mem_diamond _ _).mpr hx)).trans
        (le_mul_of_one_le_right hfy.le (one_le_exp (by positivity)))⟩
    | succ n ih =>
      obtain ⟨r,hr,hn,htt,hi⟩ := ih
      by_cases hnr : n+1 ≤ r
      · exact ⟨r,hr,hnr,by omega,hi⟩
      have hr' : r=n := by omega
      obtain ⟨k,hk,hk',hg⟩ := adaptive_step hu hC hs hc (r:=r) (by unfold t at hr; omega)
        (by unfold t at hr; omega) (hN r (by unfold t at hr; omega))
      refine ⟨r+k,by omega,by omega,by omega,?_⟩
      intro x hx
      have hstep := hg _ (by positivity : 0 ≤ f y * exp ((C+3)*r)) hi x hx
      rw [Nat.cast_add,mul_add,exp_add]
      exact hstep.trans_eq (by ring)
  refine ⟨f y*exp ((C+3)*t), by positivity, ?_⟩
  intro x
  obtain ⟨r,_,hr,ht,hg⟩ := hfull (rad x)
  have hh : |u x| ≤ f x := by unfold f; exact le_add_of_nonneg_right (by positivity)
  refine (hh.trans (hg x hr)).trans ?_
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hfy.le
  apply exp_le_exp.mpr
  have hrt : (r:ℝ) ≤ t+2*(rad x:ℝ) := by exact_mod_cast ht
  nlinarith [mul_le_mul_of_nonneg_left hrt (show 0 ≤ C+3 by linarith)]

end PlanarHarmonic
