import PlanarHarmonic.CriticalRows
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! # The critical contact estimate
The two-state method also excludes the entire nonspectral side of the real curve.
-/
noncomputable section
namespace PlanarHarmonic.Critical
open Real Finset
set_option maxHeartbeats 1400000

def edge (b : ℝ) := arcosh (2+cosh b)
def minor : ℝ := exp (-(arcosh (2+cosh 1120))-1120)

theorem minor_pos : 0 < minor := exp_pos _

theorem edge_facts {b : ℝ} (hb : |b| ≤ 1120) :
    let a := exp (-edge b)
    a ≤ 1/2 ∧ minor ≤ a ∧ minor ≤ a * exp b ∧
      4*a + a*exp b + a*exp (-b) = 1+a^2 := by
  have hb' := one_le_cosh b
  have hp : 1 ≤ 2+cosh b := by linarith
  have hu := exp_arcosh hp
  have ht : edge b ≤ arcosh (2+cosh 1120) := by
    have hc : cosh b ≤ cosh 1120 := cosh_le_cosh.mpr (by simpa using hb)
    exact (arcosh_le_arcosh (by linarith) (by linarith [one_le_cosh 1120])).mpr
      (by linarith)
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · have h : 2 ≤ exp (edge b) := by unfold edge;rw [hu];linarith [sqrt_nonneg ((2+cosh b)^2-1)]
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  · exact exp_le_exp.mpr (by linarith)
  · rw [←exp_add]
    exact exp_le_exp.mpr (by linarith [(abs_le.mp hb).1])
  · have he : cosh (edge b) = 2+cosh b := cosh_arcosh hp
    rw [Real.cosh_eq,Real.cosh_eq] at he
    have h1 : exp (-edge b) * exp (edge b) = 1 := by rw [←exp_add,neg_add_cancel,exp_zero]
    linear_combination -2*exp (-edge b)*he + h1

def Equation (u b : ℝ) (g : Field) : Prop := ∀ i j : ℤ,
  exp u * g (i+1,j) + exp (-u) * g (i-1,j) + exp b * g (i,j+1) +
    exp (-b) * g (i,j-1) = 4*g (i,j)

def modulate (u b : ℝ) (g : Field) : Rows :=
  fun i j => (-1:ℝ)^j * exp ((u-edge b)*i) * g (i,j)

theorem recurrence {u b : ℝ} {g : Field} (he : Equation u b g) (i j : ℤ) :
    let x := modulate u b g
    let a := exp (-edge b)
    x (i+1) j = 4*a*x i j + a*exp b*x i (j+1) +
      a*exp (-b)*x i (j-1) - a^2*x (i-1) j := by
  dsimp only [modulate]
  rw [Int.cast_add,Int.cast_one,Int.cast_sub,Int.cast_one,
      zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0), zpow_one,zpow_sub₀ (by norm_num : (-1:ℝ) ≠ 0),
      zpow_one,div_neg_eq_neg_div,div_one]
  have h₁ : exp ((u-edge b) * (i+1 : ℝ)) = exp ((u-edge b)*i) * exp (-edge b) * exp u := by
    rw [←exp_add,←exp_add];congr 1;ring
  have h₂ : exp ((u-edge b) * (i-1 : ℝ)) =
      exp ((u-edge b)*i) * exp (edge b) * exp (-u) := by
    rw [←exp_add,←exp_add];congr 1;ring
  have h₃ : exp (-edge b)*exp (edge b) = 1 := by rw [←exp_add,neg_add_cancel,exp_zero]
  rw [h₁,h₂]
  linear_combination ((-1:ℝ)^j * exp ((u-edge b)*i) * exp (-edge b)) * he i j +
    ((-1:ℝ)^j * exp ((u-edge b)*i) * exp (-edge b) * exp (-u) * g (i-1,j)) * h₃

def auxiliary (a : ℝ) (x : Rows) : Rows := fun i j => (x i j-a*x (i-1) j)/(1-a)

theorem aux_bound {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) (x : Rows) (i j : ℤ) :
    |auxiliary a x i j| ≤ 2*(|x i j|+|x (i-1) j|) := by
  have h : 0 < 1-a := by linarith
  rw [auxiliary,abs_div,abs_of_pos h,div_le_iff₀ h]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg ha]
  nlinarith [abs_nonneg (x i j),abs_nonneg (x (i-1) j)]

theorem chain {u b : ℝ} {g : Field} (he : Equation u b g) (hb : |b| ≤ 1120) :
    Chain minor (modulate u b g) (auxiliary (exp (-edge b)) (modulate u b g)) := by
  let a := exp (-edge b)
  let x := modulate u b g
  obtain ⟨ha,hd,hb',hs⟩ := edge_facts hb
  have hp : 0 < a := exp_pos _
  have hu : 0 < 1-a := by unfold a;linarith
  change 4*a + a*exp b + a*exp (-b) = 1+a^2 at hs
  have hr (i j : ℤ) : x (i+1) j = 4*a*x i j + a*exp b*x i (j+1) +
      a*exp (-b)*x i (j-1) - a^2*x (i-1) j := recurrence he i j
  refine ⟨minor_pos,⟨⟨3*a,a*exp b,a*exp (-b),a*(1-a),?_,hb',by positivity,by positivity,?_,?_⟩⟩,
    ⟨⟨2*a/(1-a),a*exp b/(1-a),a*exp (-b)/(1-a),a,?_,?_,by positivity,hp.le,?_,?_⟩⟩⟩
  · exact hd.trans (show a ≤ 3*a by linarith)
  · linarith
  · intro i j
    change x (i+1) j = 3*a*x i j + a*exp b*x i (j+1) +
      a*exp (-b)*x i (j-1) + a*(1-a)*auxiliary a x i j
    rw [hr,auxiliary]
    field_simp
    ring
  · rw [le_div_iff₀ hu]
    exact (mul_le_of_le_one_right minor_pos.le (by linarith : 1-a ≤ 1)).trans
      (hd.trans (show a ≤ 2*a by linarith))
  · rw [le_div_iff₀ hu]
    exact (mul_le_of_le_one_right minor_pos.le (by linarith : 1-a ≤ 1)).trans hb'
  · field_simp
    linarith
  · intro i j
    change auxiliary a x (i+1) j = (2*a/(1-a))*x i j + (a*exp b/(1-a))*x i (j+1) +
      (a*exp (-b)/(1-a))*x i (j-1) + a*auxiliary a x i j
    rw [auxiliary,add_sub_cancel_right,hr,auxiliary]
    field_simp
    ring

theorem alternates (g : Field) (u b : ℝ) :
    Alternates (fun i j => g (i,j)) (modulate u b g) := by
  intro i j h₁ h₂
  unfold modulate
  rw [zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),zpow_one]
  have hh : 0 ≤ ((-1:ℝ)^j*exp ((u-edge b)*i))^2*g (i,j)*g (i,j+1) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) h₁) h₂
  linarith

/-- There is no restriction on the positive excess u - edge b on the backward cone. -/
theorem rectangular_count {u b p : ℝ} {g : Field} {s n N : ℕ}
    (hN : 4 ≤ minor*N*(exp (-13))^2) (hn : 0 < n) (hs : 64*(N+8)^2*n ≤ s)
    (hp : 0 < p) (hp' : p ≤ 140) (hu : edge b - 1/(2*(N+8:ℝ)) ≤ u)
    (hb : |b| ≤ 1120) (he : Equation u b g) (h : |g 0| = 1)
    (hB : ∀ z ∈ square s, |g z| ≤ exp (p/(32*s)*radiusSq z)) :
    n^2 ≤ #(localNeg g s) := by
  have hm : n*(N+8) ≤ s := by
    apply le_trans _ hs
    rw [mul_comm n]
    exact Nat.mul_le_mul_right _ (by nlinarith only [Nat.zero_le N, Nat.zero_le (N^2)])
  have hms : 8*n ≤ s := by nlinarith only [hm, Nat.zero_le (n*N)]
  apply count_family (chain he hb) (fun i j => (i,j)) (fun _ _ _ _ h => Prod.mk.inj h)
    (fun _ _ => rfl) (alternates g u b) _ (aux_bound (exp_pos _).le (edge_facts hb).1 _)
    hn hms hN
  · intro i j hi hi' hj
    have hit : |(i:ℝ)| ≤ n*(N+8:ℝ) := by
      rw [←Int.cast_abs,←Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hi'
    have hjt : |(j:ℝ)| ≤ n*(N+8:ℝ) := by
      rw [←Int.cast_abs,←Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hj
    have hi0 : (i:ℝ) ≤ 0 := by exact_mod_cast hi
    have hsi : 64*(N+8:ℝ)^2*n ≤ s := by exact_mod_cast hs
    have hs0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have h₁ : (u-edge b)*i ≤ (n:ℝ)/2 := by
      have he' := mul_le_mul_of_nonpos_right hu hi0
      rw [abs_of_nonpos hi0] at hit
      have hv : -(i:ℝ)/(2*(N+8:ℝ)) ≤ (n:ℝ)/2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [neg_div,div_eq_inv_mul] at hv
      rw [one_div] at he'
      linarith
    have h₂ : p/(32*s)*radiusSq (i,j) ≤ (n:ℝ)/2 := by
      have hsq : radiusSq (i,j) ≤ 2*((n:ℝ)*(N+8))^2 := by
        unfold radiusSq
        dsimp only
        linarith [pow_le_pow_left₀ (abs_nonneg _) hit 2, pow_le_pow_left₀ (abs_nonneg _) hjt 2,
          sq_abs (i:ℝ),sq_abs (j:ℝ)]
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hsq hp.le,
        mul_le_mul_of_nonneg_right hp' (sq_nonneg ((n:ℝ)*(N+8))),
        mul_le_mul_of_nonneg_right hsi (Nat.cast_nonneg (α:=ℝ) n),sq_nonneg ((n:ℝ)*(N+8))]
    simp only [modulate,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul,
      abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hB (i,j) ((mem_square _ _).mpr
      ⟨hi'.trans hm,hj.trans hm⟩)) (exp_pos _).le).trans ?_
    rw [←exp_add]
    exact exp_le_exp.mpr (by linarith)
  · simpa [modulate] using (show |g (0,0)| = 1 from h)

def Envelope (p : ℝ) (s : ℕ) (g : Field) : Prop :=
  |g 0| = 1 ∧ ∀ z ∈ square s, |g z| ≤ exp (p/(32*s)*radiusSq z)

def Near (ε u b : ℝ) : Prop := edge b ≤ |u|+ε
def Regular (ε u b : ℝ) : Prop := |u|+ε < edge b ∧ |b|+ε < edge u

theorem reflected_count {u b p : ℝ} {g : Field} {s n N : ℕ}
    (hN : 4 ≤ minor*N*(exp (-13))^2) (hn : 0 < n) (hs : 64*(N+8)^2*n ≤ s)
    (hp : 0 < p) (hp' : p ≤ 140) (hu : Near (1/(2*(N+8:ℝ))) u b)
    (hb : |b| ≤ 1120) (he : Equation u b g) (h : Envelope p s g) :
    n^2 ≤ #(localNeg g s) := by
  unfold Near at hu
  by_cases h₀ : 0 ≤ u
  · rw [abs_of_nonneg h₀] at hu
    exact rectangular_count hN hn hs hp hp' (by linarith : edge b-1/(2*(N+8:ℝ)) ≤ u)
      hb he h.1 h.2
  rw [abs_of_neg (lt_of_not_ge h₀)] at hu
  let f : Point → Point := fun z => (-z.1,z.2)
  have hf : Function.Injective f := by intro i j hij;simpa [f] using congrArg f hij
  have he' : Equation (-u) b (g ∘ f) := by
    intro i j
    simp only [Function.comp_apply,f,neg_neg,neg_add,neg_sub]
    have hh := he (-i) j
    rw [show (1:ℤ)-i = -i+1 by ring,←sub_eq_add_neg]
    linarith
  have h' : Envelope p s (g ∘ f) := by
    refine ⟨by simpa [f] using (show |g (0,0)| = 1 from h.1),?_⟩
    intro z hz
    have hz' : f z ∈ square s := by simpa [f] using hz
    simpa [f,radiusSq] using h.2 (f z) hz'
  refine (rectangular_count hN hn hs hp hp' (by linarith : edge b-1/(2*(N+8:ℝ)) ≤ -u)
    hb he' h'.1 h'.2).trans ?_
  apply card_le_card_of_injOn f _ hf.injOn
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨by simpa [f,rad] using hz₁,hz₂⟩

theorem critical_count {u b p : ℝ} {g : Field} {s n N : ℕ}
    (hN : 4 ≤ minor*N*(exp (-13))^2) (hn : 0 < n) (hs : 64*(N+8)^2*n ≤ s)
    (hp : 0 < p) (hp' : p ≤ 140) (hu : ¬Regular (1/(2*(N+8:ℝ))) u b)
    (hb : |u|+|b| ≤ 8*p) (he : Equation u b g) (h : Envelope p s g) :
    n^2 ≤ #(localNeg g s) := by
  by_cases h₀ : Near (1/(2*(N+8:ℝ))) u b
  · exact reflected_count hN hn hs hp hp' h₀ (by linarith [abs_nonneg u]) he h
  have h₁ : Near (1/(2*(N+8:ℝ))) b u :=
    le_of_not_gt (fun hh => hu ⟨lt_of_not_ge h₀,hh⟩)
  have he' : Equation b u (g ∘ Prod.swap) := by
    intro i j
    simp only [Function.comp_apply,Prod.swap_prod_mk]
    linarith [he j i]
  have h' : Envelope p s (g ∘ Prod.swap) := by
    refine ⟨by simpa using h.1,?_⟩
    intro z hz
    simpa [radiusSq,add_comm] using h.2 z.swap (by simpa [and_comm] using hz)
  refine (reflected_count hN hn hs hp hp' h₁ (by linarith [abs_nonneg b]) he' h').trans ?_
  apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨by simpa [rad,add_comm] using hz₁,hz₂⟩

theorem critical_density :
    ∃ (ε η : ℝ) (D : ℕ), 0 < ε ∧ 0 < η ∧ ∀ (p u b : ℝ) (s : ℕ) (g : Field),
      D ≤ s → 0 < p → p ≤ 140 → |u|+|b| ≤ 8*p →
      Equation u b g → Envelope p s g → ¬Regular ε u b →
      η*(s:ℝ)^2 ≤ #(localNeg g s) := by
  have hδ := minor_pos
  obtain ⟨N,hN⟩ := exists_nat_gt (4/(minor * (exp (-13))^2))
  rw [div_lt_iff₀ (by positivity)] at hN
  let D := 64*(N+8)^2
  have hD : 0 < D := by unfold D;positivity
  refine ⟨1/(2*(N+8:ℝ)),1/(2*(D:ℝ))^2,D,by positivity,by positivity,?_⟩
  intro p u b s g hs hp hp' hb he h hu
  have hl : 0 < s/D := Nat.div_pos hs hD
  have hh := critical_count (N:=N) (by linarith only [hN]) hl
    (Nat.mul_div_le s D) hp hp' hu hb he h
  apply le_trans _ (Nat.cast_le.mpr hh)
  rw [Nat.cast_pow,one_div,inv_mul_le_iff₀ (by positivity)]
  have hk : s ≤ 2*D*(s/D) := by
    have hj := Nat.div_add_mod s D
    have hm := Nat.mod_lt s hD
    nlinarith [Nat.mul_le_mul_left D hl]
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) 2

end PlanarHarmonic.Critical
