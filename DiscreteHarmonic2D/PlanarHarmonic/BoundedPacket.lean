import PlanarHarmonic.Frozen

/-! The regular analytic task can be posed solely on uniformly bounded boxes. -/
noncomputable section
namespace PlanarHarmonic.Packet
open Critical Real Filter

/-- A regular tilted solution bounded by exp(1/16) in a box of radius R.
There is one absolute-scale accuracy requirement, on a fixed fraction
of this box. The fraction may depend on the gap ε alone. -/
def BoundedPacket : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, 14 ≤ C ∧
    ∀ (R : ℕ) (u b : ℝ) (g : Field), C ≤ R → C ≤ (|u|+|b|)*R →
      |u|+|b| ≤ 1120 → Regular ε u b → Equation u b g → |g 0| = 1 →
      (∀ z ∈ square R, |g z| ≤ exp (1/16)) → Frozen g u b (R/C)

theorem choose_radius {p : ℝ} {s C : ℕ} (hC : 14 ≤ C) (hp : 0 < p) (ht : p ≤ 140)
    (hs : 0 < s) (hb : (((512*C)^2:ℕ):ℝ) ≤ p*s) :
    ∃ R : ℕ, C ≤ R ∧ (C:ℝ) ≤ p/256*R ∧ R ≤ s ∧
      p*R^2 ≤ (s:ℝ) ∧ (s:ℝ) ≤ ((16*C^2:ℕ):ℝ)*p*↑(R/C)^2 := by
  let R := ⌊√(s/p)⌋₊
  have hra : ((R:ℝ)) ≤ √(s/p) := Nat.floor_le (sqrt_nonneg _)
  have hrb : √(s/p) < (R:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ : p*(R:ℝ)^2 ≤ s := by
    rw [mul_comm,←le_div_iff₀ hp]
    exact (pow_le_pow_left₀ (by positivity) hra 2).trans_eq (sq_sqrt (by positivity))
  have h₂ : (s:ℝ) < p*((R:ℝ)+1)^2 := by
    rw [mul_comm,←div_lt_iff₀ hp]
    exact (sq_sqrt (by positivity : 0 ≤ (s:ℝ)/p)).symm.trans_lt
      (pow_lt_pow_left₀ hrb (sqrt_nonneg _) (by decide))
  have hc : (14:ℝ) ≤ C := by exact_mod_cast hC
  push_cast at hb
  have h₃ : 512*(C:ℝ) ≤ p*(R+1:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hb,mul_le_mul_of_nonneg_left h₂.le hp.le]
  have h₄ : (C:ℝ) ≤ p/256*R := by linarith
  have h₅ : C ≤ R := by
    exact_mod_cast (by linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) R)]
      : (C:ℝ) ≤ R)
  have h₆ : (R:ℝ) ≤ s := by
    have he : 1 ≤ p*R := by linarith
    linarith only [h₁,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) R)]
  have h₇ : (R:ℝ)+1 ≤ 4*C*(↑(R/C):ℝ) := by
    have hq := Nat.div_pos h₅ (by omega)
    have hv : R+1 ≤ 4*C*(R/C) := by
      have hd := Nat.div_add_mod R C
      have hm := Nat.mod_lt R (show 0<C by omega)
      nlinarith [Nat.mul_le_mul_left C hq]
    exact_mod_cast hv
  refine ⟨R,h₅,h₄,by exact_mod_cast h₆,h₁,?_⟩
  push_cast
  linarith only [h₂,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₇ 2) hp.le]

theorem BoundedPacket.frozen (H : BoundedPacket) : FrozenEstimate := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := H ε hε
  refine ⟨16*C^2,(512*C)^2,?_⟩
  intro p s hs hp ht hb
  obtain ⟨R,hr,hg,hr',hu,hv⟩ := choose_radius hC hp ht hs hb
  refine ⟨R/C,Nat.div_pos hr (by omega),
    (Nat.mul_le_mul_right _ hC).trans ((Nat.mul_div_le R C).trans hr'),hv,?_⟩
  intro u b g h₁ h₂ hreg he h₀
  apply h R u b g hr (hg.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
    (by linarith) hreg he h₀.1
  intro z hz
  apply (h₀.2 z (square_mono hr' hz)).trans
  apply exp_le_exp.mpr
  rw [mem_square] at hz
  have aux {i : ℤ} (hi : i.natAbs ≤ R) : (i:ℝ)^2 ≤ (R:ℝ)^2 := by
    rw [←sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [←Int.cast_abs,←Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hi
  have hsq : radiusSq z ≤ 2*(R:ℝ)^2 := by
    unfold radiusSq
    linarith only [aux hz.1,aux hz.2]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hu,mul_le_mul_of_nonneg_left hsq hp.le]

theorem planar_of_bounded_packet (hf : BoundedPacket) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Field, Harmonic u →
      (¬Constant u → (∀ a b : ℝ, a ≤ b →
        c ≤ limsup (fun n => min (Density n (fun z => u z < a))
          (Density n (fun z => b < u z))) atTop) ∧
        (∃ R : ℕ → ℕ, StrictMono R ∧ ∀ j : ℕ, Both u (-(j:ℝ)) j c (R j))) ∧
      ((∀ᶠ n in atTop, Many (1-c/2) n (fun x => 0 ≤ u x)) → Constant u) :=
  planar_of_frozen hf.frozen

end PlanarHarmonic.Packet
